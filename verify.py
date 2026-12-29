import argparse,csv,json,os,re,subprocess,tempfile
from pathlib import Path
from tools.shape import statements,HEAD
ROOT=Path(__file__).resolve().parent
def read(p):return (ROOT/p).read_text(encoding="utf-8-sig")
def require(test,message):
    if not test:raise RuntimeError(message)
def path(mod):return mod.replace(".","/")+".lean"
def imports(mod):return re.findall(r'(?m)^import (\S+)',read(path(mod)))
def run(cmd,env):
    p=subprocess.run(cmd,cwd=ROOT,env=env,capture_output=True)
    out=(p.stdout+p.stderr).decode("utf-8","replace")
    if p.returncode:raise RuntimeError(" ".join(cmd)+"\n"+out[-4000:])
    return out
def setup(core):
    config=json.loads(read("comparator.json"))
    rows=list(csv.DictReader(read("Theorems.csv").splitlines()))
    names=[r["theorem"] for r in rows]
    require(config["permitted_axioms"]==["propext","Quot.sound","Classical.choice"],"axiom policy changed")
    require(config["challenge_module"]=="Challenge" and config["solution_module"]=="Results.All","unexpected roots")
    require(names==config["theorem_names"] and len(set(names))==len(names),"catalog mismatch")
    standard=imports("Results.Core")
    extra=imports("Results.All")[1:]
    require(imports("Results.All")[0]=="Results.Core","missing core")
    require(imports("Statements.Core")==[a.replace("Results.","Statements.") for a in standard],"wrong statements core")
    require(imports("Challenge")==[a.replace("Results.","Statements.") for a in ["Results.Core"]+extra],"wrong challenge")
    active=standard+([] if core else extra)
    require(set(standard+extra)=={"Results."+r["module"] for r in rows},"module mismatch")
    for mod in active:
        s=read(path(mod))
        t=read(path(mod.replace("Results.","Statements.")))
        require(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|extern|run_tac|implemented_by|macro|elab|run_cmd)\b|#eval|import (?:Statements|Challenge)',s),mod+" contains a forbidden directive")
        require(statements(s)==t,mod+" statement file differs")
        n=sum(r["module"]==mod[8:] for r in rows)
        require(n==len(list(HEAD.finditer(s)))==t.count("by sorry"),mod+" count differs")
    return active,[r["theorem"] for r in rows if "Results."+r["module"] in active],set(config["permitted_axioms"])
def inspect(mod,work,env):
    body=read("tools/Inspect.lean").replace('"NAMES"',json.dumps((work/"names.txt").as_posix()))
    test=work/"Inspection.lean"
    test.write_bytes(("import "+mod+"\n"+body).encode("utf8"))
    output=run(["lean","-j1",str(test)],env)
    data={}
    for line in output.splitlines():
        if line.startswith("CERT "):
            name,(ax,(universes,expr))=json.loads(line[5:])
            require(name not in data,"duplicate "+name)
            data[name]=(tuple(sorted(ax)),universes,expr)
    return data
def verify(work,env,core,compile=True,replay=False):
    active,names,allowed=setup(core)
    if compile:
        for side in ["Results","Statements"]:
            mods=[s.replace("Results.",side+".") for s in active]+[side+".Core"]
            if not core:mods+=["Challenge" if side=="Statements" else "Results.All"]
            for i,mod in enumerate(mods,1):
                obj=work/path(mod).replace(".lean",".olean")
                obj.parent.mkdir(parents=True,exist_ok=True)
                print(f"{i}/{len(mods)} {mod}",flush=True)
                run(["lean","-j1","-o",str(obj),path(mod)],env)
    (work/"names.txt").write_bytes(("\n".join(names)+"\n").encode("utf8"))
    a=inspect("Results.Core" if core else "Results.All",work,env)
    b=inspect("Statements.Core" if core else "Challenge",work,env)
    require(a.keys()==b.keys()==set(names),"unresolved theorem names")
    for n in names:
        require(a[n][1:]==b[n][1:],"type mismatch for "+n)
        require(set(a[n][0])<=allowed,n+" depends on "+repr(a[n][0]))
        require("sorryAx" in b[n][0],"unexpected solved target "+n)
    if replay:
        for mod in active:
            print("Replaying "+mod,flush=True)
            run(["leanchecker","--verbose",mod],env)
    print(f"Verified {len(names)} named declarations in {len(active)} modules. Types match. All proof axioms are within the allowed set.")
    return a
def main():
    parser=argparse.ArgumentParser(description="Rebuild the proofs and their statement-only counterparts in a fresh directory.")
    parser.add_argument("--core",action="store_true",help="Only require the Lean toolchain")
    parser.add_argument("--packages",type=Path,help="Reuse an existing Lake packages directory at the pinned revisions")
    parser.add_argument("--replay",action="store_true",help="Also run leanchecker on each proof module")
    args=parser.parse_args()
    env=dict(os.environ,LEAN_NUM_THREADS="1")
    toolchain=read("lean-toolchain").strip().split(":v")[-1]
    version=run(["lean","--version"],env)
    require(toolchain in version,"Expected Lean "+toolchain)
    print(version.strip(),flush=True)
    with tempfile.TemporaryDirectory(prefix="what-survives-") as folder:
        roots=[folder]
        if not args.core:
            mf=json.loads(read("lake-manifest.json"))
            base=args.packages.resolve() if args.packages else ROOT/mf["packagesDir"]
            for package in mf["packages"]:
                directory=base/package["name"]
                require(directory.is_dir(),"Run lake exe cache get first, or use --core")
                if (directory/".git").exists():
                    rev=run(["git","-C",str(directory),"rev-parse","HEAD"],env).strip()
                    require(rev==package["rev"],"Dependency revision differs for "+package["name"])
            packages=[base/x["name"]/".lake/build/lib/lean" for x in mf["packages"]]
            require((packages[0]/"Mathlib.olean").is_file(),"Run lake exe cache get first, or use --core")
            roots.extend(str(x) for x in packages if x.is_dir())
        env["LEAN_PATH"]=os.pathsep.join(roots)
        verify(Path(folder),env,args.core,replay=args.replay)
if __name__=="__main__":main()
