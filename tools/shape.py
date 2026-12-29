import re
HEAD=re.compile(r"(?m)^(?:@\[simp\]\s+)?(?:theorem|lemma)\s+([^\s(:]+)")
NEXT=re.compile(r"(?m)^\S")
def cutoff(t):
 depth=0
 for m in re.finditer(r"[\(\{\[⟨⦃]|\)|\]|\}|⟩|⦄|:=|\n +\| ",t):
  z=m[0]
  if z==':=':
   if depth:continue
   part=t[:m.start()].split('\n')[-1]
   if re.search(r'\bletI?\b[^=]*$',part):continue
   return m.start()
  if z.startswith('\n'):
   if not depth:return m.start()
  elif z in "({[⟨⦃":depth+=1
  else:depth-=1
 raise ValueError("unparsed statement: "+t[:160])
def statements(s):
 s=re.sub(r'(?m)^import Results\.',"import Statements.",s)
 edits=[]
 for m in HEAD.finditer(s):
  end=NEXT.search(s,m.end())
  stop=end.start() if end else len(s)
  t=s[m.start():stop]
  edits.append((m.start(),stop,t[:cutoff(t)].rstrip()+' := by sorry\n\n'))
 for start,stop,x in reversed(edits):s=s[:start]+x+s[stop:]
 return s.rstrip()+'\n'
