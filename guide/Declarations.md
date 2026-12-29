# Statements and proofs

**Irek**

Each link goes directly to its declaration. The environment column in the [module list](Modules.md) tells you which files require Mathlib. See [verification](Verification.md) for the scope of each check.

## Balance

| Statement | Proof | Axioms |
|---|---|---|
| [`Balance.add`](../Statements/Balance.lean#L8) | [proof](../Results/Balance.lean#L8) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.mul`](../Statements/Balance.lean#L11) | [proof](../Results/Balance.lean#L14) | `propext` |
| [`Balance.congr`](../Statements/Balance.lean#L14) | [proof](../Results/Balance.lean#L22) | `Quot.sound`, `propext` |
| [`Balance.mono`](../Statements/Balance.lean#L17) | [proof](../Results/Balance.lean#L27) | `propext` |
| [`Balance.point`](../Statements/Balance.lean#L20) | [proof](../Results/Balance.lean#L35) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.zeros`](../Statements/Balance.lean#L23) | [proof](../Results/Balance.lean#L45) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.swap`](../Statements/Balance.lean#L25) | [proof](../Results/Balance.lean#L50) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.saturated`](../Statements/Balance.lean#L29) | [proof](../Results/Balance.lean#L60) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.rMass`](../Statements/Balance.lean#L76) | [proof](../Results/Balance.lean#L118) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.stochastic`](../Statements/Balance.lean#L80) | [proof](../Results/Balance.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.forces`](../Statements/Balance.lean#L83) | [proof](../Results/Balance.lean#L133) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.rowMass`](../Statements/Balance.lean#L90) | [proof](../Results/Balance.lean#L146) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.jointMass`](../Statements/Balance.lean#L94) | [proof](../Results/Balance.lean#L157) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.outputMass`](../Statements/Balance.lean#L97) | [proof](../Results/Balance.lean#L163) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.jointBound`](../Statements/Balance.lean#L100) | [proof](../Results/Balance.lean#L167) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.jointExact`](../Statements/Balance.lean#L103) | [proof](../Results/Balance.lean#L212) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.dominates`](../Statements/Balance.lean#L106) | [proof](../Results/Balance.lean#L218) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.decompose`](../Statements/Balance.lean#L109) | [proof](../Results/Balance.lean#L228) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Balance.Design.totalVariation`](../Statements/Balance.lean#L125) | [proof](../Results/Balance.lean#L253) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.positive`](../Statements/Balance.lean#L140) | [proof](../Results/Balance.lean#L288) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.mono`](../Statements/Balance.lean#L142) | [proof](../Results/Balance.lean#L297) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.ratio`](../Statements/Balance.lean#L144) | [proof](../Results/Balance.lean#L306) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.shape`](../Statements/Balance.lean#L152) | [proof](../Results/Balance.lean#L327) | `Quot.sound`, `propext` |
| [`Subsets.append`](../Statements/Balance.lean#L156) | [proof](../Results/Balance.lean#L349) | `propext` |
| [`Subsets.count`](../Statements/Balance.lean#L158) | [proof](../Results/Balance.lean#L354) | `Quot.sound`, `propext` |
| [`Subsets.legal_iff`](../Statements/Balance.lean#L168) | [proof](../Results/Balance.lean#L381) | `Quot.sound`, `propext` |
| [`Subsets.dropOne`](../Statements/Balance.lean#L171) | [proof](../Results/Balance.lean#L385) | `Quot.sound`, `propext` |
| [`Subsets.partition`](../Statements/Balance.lean#L174) | [proof](../Results/Balance.lean#L399) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.balanced`](../Statements/Balance.lean#L179) | [proof](../Results/Balance.lean#L417) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.bounded`](../Statements/Balance.lean#L183) | [proof](../Results/Balance.lean#L430) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Subsets.globalConverter`](../Statements/Balance.lean#L199) | [proof](../Results/Balance.lean#L462) | `Classical.choice`, `Quot.sound`, `propext` |

## BatchA

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchA.saturation`](../Statements/BatchA.lean#L9) | [proof](../Results/BatchA.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.inv101`](../Statements/BatchA.lean#L15) | [proof](../Results/BatchA.lean#L28) | none |
| [`BatchA.cancel101`](../Statements/BatchA.lean#L18) | [proof](../Results/BatchA.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.partner101`](../Statements/BatchA.lean#L23) | [proof](../Results/BatchA.lean#L55) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.intersections101`](../Statements/BatchA.lean#L26) | [proof](../Results/BatchA.lean#L67) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.inverse101`](../Statements/BatchA.lean#L38) | [proof](../Results/BatchA.lean#L91) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.lift101`](../Statements/BatchA.lean#L42) | [proof](../Results/BatchA.lean#L97) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.exactCross`](../Statements/BatchA.lean#L46) | [proof](../Results/BatchA.lean#L110) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.ternaryRow`](../Statements/BatchA.lean#L50) | [proof](../Results/BatchA.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.oddLower`](../Statements/BatchA.lean#L57) | [proof](../Results/BatchA.lean#L137) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.evenLower`](../Statements/BatchA.lean#L60) | [proof](../Results/BatchA.lean#L141) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.oddPath`](../Statements/BatchA.lean#L72) | [proof](../Results/BatchA.lean#L154) | `propext` |
| [`BatchA.twoRows`](../Statements/BatchA.lean#L82) | [proof](../Results/BatchA.lean#L181) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.winsCost`](../Statements/BatchA.lean#L92) | [proof](../Results/BatchA.lean#L195) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.rowQuota`](../Statements/BatchA.lean#L95) | [proof](../Results/BatchA.lean#L206) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.allQuotas`](../Statements/BatchA.lean#L98) | [proof](../Results/BatchA.lean#L216) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.moments`](../Statements/BatchA.lean#L108) | [proof](../Results/BatchA.lean#L233) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.coinPenalties`](../Statements/BatchA.lean#L112) | [proof](../Results/BatchA.lean#L242) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.middleHidden`](../Statements/BatchA.lean#L120) | [proof](../Results/BatchA.lean#L253) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchA.deletion`](../Statements/BatchA.lean#L124) | [proof](../Results/BatchA.lean#L260) | none |
| [`BatchA.budgets`](../Statements/BatchA.lean#L132) | [proof](../Results/BatchA.lean#L280) | `Classical.choice`, `Quot.sound`, `propext` |

## BatchB

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchB.agreement`](../Statements/BatchB.lean#L9) | [proof](../Results/BatchB.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.errorCriterion`](../Statements/BatchB.lean#L23) | [proof](../Results/BatchB.lean#L37) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.wordCriterion`](../Statements/BatchB.lean#L38) | [proof](../Results/BatchB.lean#L60) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.modFive`](../Statements/BatchB.lean#L47) | [proof](../Results/BatchB.lean#L106) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.infiniteOrder`](../Statements/BatchB.lean#L50) | [proof](../Results/BatchB.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.rotationOrder`](../Statements/BatchB.lean#L58) | [proof](../Results/BatchB.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.signCapacity`](../Statements/BatchB.lean#L75) | [proof](../Results/BatchB.lean#L163) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.decodedBound`](../Statements/BatchB.lean#L78) | [proof](../Results/BatchB.lean#L184) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.fourCallTail`](../Statements/BatchB.lean#L82) | [proof](../Results/BatchB.lean#L212) | none |
| [`BatchB.magCases`](../Statements/BatchB.lean#L89) | [proof](../Results/BatchB.lean#L219) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.amplitude`](../Statements/BatchB.lean#L91) | [proof](../Results/BatchB.lean#L223) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.sqMag`](../Statements/BatchB.lean#L100) | [proof](../Results/BatchB.lean#L238) | `propext` |
| [`BatchB.sqMono`](../Statements/BatchB.lean#L102) | [proof](../Results/BatchB.lean#L244) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.bestSign`](../Statements/BatchB.lean#L104) | [proof](../Results/BatchB.lean#L251) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.partition`](../Statements/BatchB.lean#L112) | [proof](../Results/BatchB.lean#L280) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.sqNonneg`](../Statements/BatchB.lean#L124) | [proof](../Results/BatchB.lean#L302) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.powAdd`](../Statements/BatchB.lean#L126) | [proof](../Results/BatchB.lean#L309) | `propext` |
| [`BatchB.prodMon`](../Statements/BatchB.lean#L130) | [proof](../Results/BatchB.lean#L317) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.evenPos`](../Statements/BatchB.lean#L133) | [proof](../Results/BatchB.lean#L323) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.oddBound`](../Statements/BatchB.lean#L136) | [proof](../Results/BatchB.lean#L328) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.polyBound`](../Statements/BatchB.lean#L139) | [proof](../Results/BatchB.lean#L339) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchB.rationalRoot`](../Statements/BatchB.lean#L145) | [proof](../Results/BatchB.lean#L362) | `Classical.choice`, `Quot.sound`, `propext` |

## BatchC

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchC.p11small`](../Statements/BatchC.lean#L26) | [proof](../Results/BatchC.lean#L26) | none |
| [`BatchC.p11first`](../Statements/BatchC.lean#L70) | [proof](../Results/BatchC.lean#L71) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p11second`](../Statements/BatchC.lean#L72) | [proof](../Results/BatchC.lean#L73) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p11third`](../Statements/BatchC.lean#L74) | [proof](../Results/BatchC.lean#L75) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p12middle`](../Statements/BatchC.lean#L76) | [proof](../Results/BatchC.lean#L77) | none |
| [`BatchC.p12full`](../Statements/BatchC.lean#L85) | [proof](../Results/BatchC.lean#L87) | none |
| [`BatchC.p12hockey`](../Statements/BatchC.lean#L97) | [proof](../Results/BatchC.lean#L100) | none |
| [`BatchC.p13shift`](../Statements/BatchC.lean#L99) | [proof](../Results/BatchC.lean#L107) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p13max`](../Statements/BatchC.lean#L102) | [proof](../Results/BatchC.lean#L118) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p13count`](../Statements/BatchC.lean#L111) | [proof](../Results/BatchC.lean#L136) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p13improve`](../Statements/BatchC.lean#L114) | [proof](../Results/BatchC.lean#L146) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.tangent`](../Statements/BatchC.lean#L119) | [proof](../Results/BatchC.lean#L153) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.tangentEq`](../Statements/BatchC.lean#L121) | [proof](../Results/BatchC.lean#L167) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.tangentSum`](../Statements/BatchC.lean#L123) | [proof](../Results/BatchC.lean#L172) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.balancedSum`](../Statements/BatchC.lean#L126) | [proof](../Results/BatchC.lean#L182) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.terminal`](../Statements/BatchC.lean#L129) | [proof](../Results/BatchC.lean#L193) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p13balanced`](../Statements/BatchC.lean#L132) | [proof](../Results/BatchC.lean#L207) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.distribute`](../Statements/BatchC.lean#L140) | [proof](../Results/BatchC.lean#L229) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p13exist`](../Statements/BatchC.lean#L144) | [proof](../Results/BatchC.lean#L251) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p14twoMeans`](../Statements/BatchC.lean#L151) | [proof](../Results/BatchC.lean#L281) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p14branch`](../Statements/BatchC.lean#L163) | [proof](../Results/BatchC.lean#L294) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p15reflection`](../Statements/BatchC.lean#L171) | [proof](../Results/BatchC.lean#L308) | none |
| [`BatchC.p15powers`](../Statements/BatchC.lean#L184) | [proof](../Results/BatchC.lean#L323) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.p15overlap`](../Statements/BatchC.lean#L188) | [proof](../Results/BatchC.lean#L338) | `Classical.choice`, `Quot.sound`, `propext` |

## BatchD

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchD.rank3_max`](../Statements/BatchD.lean#L5) | [proof](../Results/BatchD.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.rank3_table`](../Statements/BatchD.lean#L9) | [proof](../Results/BatchD.lean#L10) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.rank3_solution`](../Statements/BatchD.lean#L15) | [proof](../Results/BatchD.lean#L17) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.diag_recurrence`](../Statements/BatchD.lean#L26) | [proof](../Results/BatchD.lean#L39) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.off_recurrence`](../Statements/BatchD.lean#L31) | [proof](../Results/BatchD.lean#L46) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.diag_closed`](../Statements/BatchD.lean#L35) | [proof](../Results/BatchD.lean#L52) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.off_closed`](../Statements/BatchD.lean#L38) | [proof](../Results/BatchD.lean#L60) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.word_flip`](../Statements/BatchD.lean#L41) | [proof](../Results/BatchD.lean#L72) | none |
| [`BatchD.preview_joint`](../Statements/BatchD.lean#L54) | [proof](../Results/BatchD.lean#L88) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.preview_tv`](../Statements/BatchD.lean#L58) | [proof](../Results/BatchD.lean#L105) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.preview4_joint`](../Statements/BatchD.lean#L64) | [proof](../Results/BatchD.lean#L120) | none |
| [`BatchD.bell_excess`](../Statements/BatchD.lean#L72) | [proof](../Results/BatchD.lean#L128) | `Classical.choice`, `propext` |
| [`BatchD.antisym_excess`](../Statements/BatchD.lean#L76) | [proof](../Results/BatchD.lean#L134) | `Classical.choice`, `propext` |
| [`BatchD.square_gap`](../Statements/BatchD.lean#L80) | [proof](../Results/BatchD.lean#L140) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.filter_optimum`](../Statements/BatchD.lean#L83) | [proof](../Results/BatchD.lean#L156) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.filter_equality`](../Statements/BatchD.lean#L87) | [proof](../Results/BatchD.lean#L168) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.run_union`](../Statements/BatchD.lean#L90) | [proof](../Results/BatchD.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.run_horizon`](../Statements/BatchD.lean#L97) | [proof](../Results/BatchD.lean#L203) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.horizon_exact`](../Statements/BatchD.lean#L100) | [proof](../Results/BatchD.lean#L211) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.walk_bound`](../Statements/BatchD.lean#L106) | [proof](../Results/BatchD.lean#L223) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.first_walk`](../Statements/BatchD.lean#L112) | [proof](../Results/BatchD.lean#L242) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.first_walk_attained`](../Statements/BatchD.lean#L117) | [proof](../Results/BatchD.lean#L261) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchD.parity2`](../Statements/BatchD.lean#L129) | [proof](../Results/BatchD.lean#L283) | none |

## BatchE

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchE.qutritPeriods`](../Statements/BatchE.lean#L10) | [proof](../Results/BatchE.lean#L10) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.localMoves`](../Statements/BatchE.lean#L28) | [proof](../Results/BatchE.lean#L29) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.fill`](../Statements/BatchE.lean#L32) | [proof](../Results/BatchE.lean#L42) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.noBlockPeriod`](../Statements/BatchE.lean#L35) | [proof](../Results/BatchE.lean#L64) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.segmentSum`](../Statements/BatchE.lean#L44) | [proof](../Results/BatchE.lean#L100) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.cycleLeaf`](../Statements/BatchE.lean#L47) | [proof](../Results/BatchE.lean#L115) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.signCycle`](../Statements/BatchE.lean#L57) | [proof](../Results/BatchE.lean#L140) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.pairedExpansion`](../Statements/BatchE.lean#L60) | [proof](../Results/BatchE.lean#L155) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.oneStep`](../Statements/BatchE.lean#L73) | [proof](../Results/BatchE.lean#L175) | `propext` |
| [`BatchE.totalsLinear`](../Statements/BatchE.lean#L82) | [proof](../Results/BatchE.lean#L192) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.wordsLinear`](../Statements/BatchE.lean#L85) | [proof](../Results/BatchE.lean#L201) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.prepend`](../Statements/BatchE.lean#L101) | [proof](../Results/BatchE.lean#L222) | `propext` |
| [`BatchE.sumZero`](../Statements/BatchE.lean#L104) | [proof](../Results/BatchE.lean#L226) | `Quot.sound`, `propext` |
| [`BatchE.centeredStep`](../Statements/BatchE.lean#L106) | [proof](../Results/BatchE.lean#L237) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.offDiagonal`](../Statements/BatchE.lean#L114) | [proof](../Results/BatchE.lean#L249) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.diagonal`](../Statements/BatchE.lean#L118) | [proof](../Results/BatchE.lean#L261) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.uniformSix`](../Statements/BatchE.lean#L123) | [proof](../Results/BatchE.lean#L291) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.countMassFormula`](../Statements/BatchE.lean#L141) | [proof](../Results/BatchE.lean#L316) | `propext` |
| [`BatchE.observedIff`](../Statements/BatchE.lean#L148) | [proof](../Results/BatchE.lean#L326) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchE.forecastSix`](../Statements/BatchE.lean#L152) | [proof](../Results/BatchE.lean#L349) | `Classical.choice`, `Quot.sound`, `propext` |

## BatchF

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchF.cycleMask`](../Statements/BatchF.lean#L5) | [proof](../Results/BatchF.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.upperFour`](../Statements/BatchF.lean#L15) | [proof](../Results/BatchF.lean#L16) | `propext` |
| [`BatchF.inverseFour`](../Statements/BatchF.lean#L27) | [proof](../Results/BatchF.lean#L28) | `propext` |
| [`BatchF.lowerFour`](../Statements/BatchF.lean#L37) | [proof](../Results/BatchF.lean#L38) | `propext` |
| [`BatchF.laguerreLoss`](../Statements/BatchF.lean#L40) | [proof](../Results/BatchF.lean#L42) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.laguerreProduct`](../Statements/BatchF.lean#L48) | [proof](../Results/BatchF.lean#L65) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.cubeBox`](../Statements/BatchF.lean#L65) | [proof](../Results/BatchF.lean#L100) | none |
| [`BatchF.discriminant`](../Statements/BatchF.lean#L72) | [proof](../Results/BatchF.lean#L107) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.mixPreserves`](../Statements/BatchF.lean#L78) | [proof](../Results/BatchF.lean#L120) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.coneComparison`](../Statements/BatchF.lean#L82) | [proof](../Results/BatchF.lean#L133) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.coneDiscriminant`](../Statements/BatchF.lean#L87) | [proof](../Results/BatchF.lean#L149) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.testingGap`](../Statements/BatchF.lean#L97) | [proof](../Results/BatchF.lean#L170) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.testingL1`](../Statements/BatchF.lean#L103) | [proof](../Results/BatchF.lean#L194) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.ratioReduction`](../Statements/BatchF.lean#L109) | [proof](../Results/BatchF.lean#L211) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.squareThreshold`](../Statements/BatchF.lean#L114) | [proof](../Results/BatchF.lean#L231) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchF.orbitPeak`](../Statements/BatchF.lean#L117) | [proof](../Results/BatchF.lean#L248) | `Classical.choice`, `Quot.sound`, `propext` |

## Decks

| Statement | Proof | Axioms |
|---|---|---|
| [`Decks.forward_lower`](../Statements/Decks.lean#L53) | [proof](../Results/Decks.lean#L53) | `propext` |
| [`Decks.backward_lower`](../Statements/Decks.lean#L56) | [proof](../Results/Decks.lean#L70) | `Classical.choice`, `propext` |
| [`Decks.forward_attains`](../Statements/Decks.lean#L59) | [proof](../Results/Decks.lean#L100) | `propext` |
| [`Decks.backward_attains`](../Statements/Decks.lean#L63) | [proof](../Results/Decks.lean#L111) | `propext` |
| [`Decks.directed_errors`](../Statements/Decks.lean#L68) | [proof](../Results/Decks.lean#L123) | `Classical.choice`, `propext` |
| [`Decks.every_grid`](../Statements/Decks.lean#L86) | [proof](../Results/Decks.lean#L146) | `Classical.choice`, `Quot.sound`, `propext` |

## Envelope

| Statement | Proof | Axioms |
|---|---|---|
| [`Envelope.table`](../Statements/Envelope.lean#L19) | [proof](../Results/Envelope.lean#L19) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.bound`](../Statements/Envelope.lean#L26) | [proof](../Results/Envelope.lean#L35) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.crossing`](../Statements/Envelope.lean#L33) | [proof](../Results/Envelope.lean#L51) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.firstRange`](../Statements/Envelope.lean#L36) | [proof](../Results/Envelope.lean#L56) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.secondRange`](../Statements/Envelope.lean#L42) | [proof](../Results/Envelope.lean#L65) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.thirdRange`](../Statements/Envelope.lean#L46) | [proof](../Results/Envelope.lean#L73) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.uniform`](../Statements/Envelope.lean#L49) | [proof](../Results/Envelope.lean#L81) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.lowRows`](../Statements/Envelope.lean#L51) | [proof](../Results/Envelope.lean#L85) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.minimax`](../Statements/Envelope.lean#L55) | [proof](../Results/Envelope.lean#L94) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.middleRow`](../Statements/Envelope.lean#L60) | [proof](../Results/Envelope.lean#L114) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.highRow`](../Statements/Envelope.lean#L63) | [proof](../Results/Envelope.lean#L121) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Envelope.noInfo`](../Statements/Envelope.lean#L66) | [proof](../Results/Envelope.lean#L128) | `Classical.choice`, `Quot.sound`, `propext` |

## Halves

| Statement | Proof | Axioms |
|---|---|---|
| [`Halves.swap`](../Statements/Halves.lean#L14) | [proof](../Results/Halves.lean#L14) | none |
| [`Halves.onto`](../Statements/Halves.lean#L16) | [proof](../Results/Halves.lean#L17) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.stays`](../Statements/Halves.lean#L21) | [proof](../Results/Halves.lean#L67) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.sameSide`](../Statements/Halves.lean#L24) | [proof](../Results/Halves.lean#L91) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.noLess`](../Statements/Halves.lean#L27) | [proof](../Results/Halves.lean#L98) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.fixedLabel`](../Statements/Halves.lean#L30) | [proof](../Results/Halves.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.pairsSize`](../Statements/Halves.lean#L37) | [proof](../Results/Halves.lean#L126) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.pairsCover`](../Statements/Halves.lean#L39) | [proof](../Results/Halves.lean#L140) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.designSize`](../Statements/Halves.lean#L44) | [proof](../Results/Halves.lean#L154) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Halves.designSeparates`](../Statements/Halves.lean#L46) | [proof](../Results/Halves.lean#L158) | `Classical.choice`, `Quot.sound`, `propext` |

## Jacobi

| Statement | Proof | Axioms |
|---|---|---|
| [`Jacobi.firstVisit`](../Statements/Jacobi.lean#L12) | [proof](../Results/Jacobi.lean#L12) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.perturbation`](../Statements/Jacobi.lean#L15) | [proof](../Results/Jacobi.lean#L28) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.dotAdd`](../Statements/Jacobi.lean#L35) | [proof](../Results/Jacobi.lean#L65) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.dotSpot`](../Statements/Jacobi.lean#L38) | [proof](../Results/Jacobi.lean#L73) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.dotEntry`](../Statements/Jacobi.lean#L41) | [proof](../Results/Jacobi.lean#L86) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.powerEq`](../Statements/Jacobi.lean#L47) | [proof](../Results/Jacobi.lean#L100) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.matrixMoment`](../Statements/Jacobi.lean#L52) | [proof](../Results/Jacobi.lean#L113) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.firstMoment`](../Statements/Jacobi.lean#L55) | [proof](../Results/Jacobi.lean#L119) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.threeLaws`](../Statements/Jacobi.lean#L59) | [proof](../Results/Jacobi.lean#L128) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.blockLaw`](../Statements/Jacobi.lean#L75) | [proof](../Results/Jacobi.lean#L149) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.blockConstant`](../Statements/Jacobi.lean#L80) | [proof](../Results/Jacobi.lean#L172) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.blockPair`](../Statements/Jacobi.lean#L83) | [proof](../Results/Jacobi.lean#L176) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.leafConstant`](../Statements/Jacobi.lean#L100) | [proof](../Results/Jacobi.lean#L200) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.leafPair`](../Statements/Jacobi.lean#L104) | [proof](../Results/Jacobi.lean#L213) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.scorePair`](../Statements/Jacobi.lean#L112) | [proof](../Results/Jacobi.lean#L239) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.hidden`](../Statements/Jacobi.lean#L116) | [proof](../Results/Jacobi.lean#L253) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.evenBefore`](../Statements/Jacobi.lean#L121) | [proof](../Results/Jacobi.lean#L260) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.evenArrival`](../Statements/Jacobi.lean#L125) | [proof](../Results/Jacobi.lean#L266) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.nextMoment`](../Statements/Jacobi.lean#L129) | [proof](../Results/Jacobi.lean#L295) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.revealed`](../Statements/Jacobi.lean#L140) | [proof](../Results/Jacobi.lean#L307) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.yesLength`](../Statements/Jacobi.lean#L149) | [proof](../Results/Jacobi.lean#L322) | `propext` |
| [`Jacobi.yesMoment`](../Statements/Jacobi.lean#L151) | [proof](../Results/Jacobi.lean#L325) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.scores`](../Statements/Jacobi.lean#L163) | [proof](../Results/Jacobi.lean#L341) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.lengthBounds`](../Statements/Jacobi.lean#L171) | [proof](../Results/Jacobi.lean#L354) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.noCritical`](../Statements/Jacobi.lean#L177) | [proof](../Results/Jacobi.lean#L373) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Jacobi.threshold`](../Statements/Jacobi.lean#L180) | [proof](../Results/Jacobi.lean#L381) | `Classical.choice`, `Quot.sound`, `propext` |

## Parity

| Statement | Proof | Axioms |
|---|---|---|
| [`Parity.chooseAbove`](../Statements/Parity.lean#L21) | [proof](../Results/Parity.lean#L21) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.weightZero`](../Statements/Parity.lean#L23) | [proof](../Results/Parity.lean#L31) | `propext` |
| [`Parity.weightNext`](../Statements/Parity.lean#L25) | [proof](../Results/Parity.lean#L34) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.shiftSum`](../Statements/Parity.lean#L28) | [proof](../Results/Parity.lean#L42) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.binomialDifference`](../Statements/Parity.lean#L33) | [proof](../Results/Parity.lean#L54) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.diffAdd`](../Statements/Parity.lean#L36) | [proof](../Results/Parity.lean#L69) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.diffScale`](../Statements/Parity.lean#L39) | [proof](../Results/Parity.lean#L75) | `propext` |
| [`Parity.diffIndex`](../Statements/Parity.lean#L42) | [proof](../Results/Parity.lean#L81) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.goneLater`](../Statements/Parity.lean#L48) | [proof](../Results/Parity.lean#L97) | `propext` |
| [`Parity.goneIndex`](../Statements/Parity.lean#L51) | [proof](../Results/Parity.lean#L105) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.polynomialOrder`](../Statements/Parity.lean#L58) | [proof](../Results/Parity.lean#L115) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.goneProduct`](../Statements/Parity.lean#L60) | [proof](../Results/Parity.lean#L125) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.alternatingKernel`](../Statements/Parity.lean#L64) | [proof](../Results/Parity.lean#L159) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.prefixAdd`](../Statements/Parity.lean#L71) | [proof](../Results/Parity.lean#L176) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.preserveTests`](../Statements/Parity.lean#L74) | [proof](../Results/Parity.lean#L182) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.weightNonzero`](../Statements/Parity.lean#L79) | [proof](../Results/Parity.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.leadingDifference`](../Statements/Parity.lean#L81) | [proof](../Results/Parity.lean#L209) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.vanishingBlock`](../Statements/Parity.lean#L84) | [proof](../Results/Parity.lean#L226) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.dropTrailing`](../Statements/Parity.lean#L87) | [proof](../Results/Parity.lean#L235) | `propext` |
| [`Parity.noRelation`](../Statements/Parity.lean#L89) | [proof](../Results/Parity.lean#L240) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.combineSpec`](../Statements/Parity.lean#L98) | [proof](../Results/Parity.lean#L274) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.timesRootSpec`](../Statements/Parity.lean#L104) | [proof](../Results/Parity.lean#L296) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.lastZero`](../Statements/Parity.lean#L112) | [proof](../Results/Parity.lean#L306) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.firstCoordinates`](../Statements/Parity.lean#L115) | [proof](../Results/Parity.lean#L318) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.nodeLength`](../Statements/Parity.lean#L123) | [proof](../Results/Parity.lean#L359) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.nodeRoot`](../Statements/Parity.lean#L125) | [proof](../Results/Parity.lean#L364) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.nodeNonzero`](../Statements/Parity.lean#L127) | [proof](../Results/Parity.lean#L373) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.scaledEval`](../Statements/Parity.lean#L129) | [proof](../Results/Parity.lean#L380) | `Classical.choice`, `propext` |
| [`Parity.interpolate`](../Statements/Parity.lean#L132) | [proof](../Results/Parity.lean#L388) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.residualSum`](../Statements/Parity.lean#L136) | [proof](../Results/Parity.lean#L421) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.zeroPrefix`](../Statements/Parity.lean#L141) | [proof](../Results/Parity.lean#L434) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.kernelClassification`](../Statements/Parity.lean#L144) | [proof](../Results/Parity.lean#L441) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.positiveKernel`](../Statements/Parity.lean#L149) | [proof](../Results/Parity.lean#L478) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.signPower`](../Statements/Parity.lean#L153) | [proof](../Results/Parity.lean#L488) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.signConstraint`](../Statements/Parity.lean#L160) | [proof](../Results/Parity.lean#L500) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Parity.feasibleKernel`](../Statements/Parity.lean#L164) | [proof](../Results/Parity.lean#L514) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.coin`](../Statements/Parity.lean#L178) | [proof](../Results/Parity.lean#L538) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.wordOrder`](../Statements/Parity.lean#L188) | [proof](../Results/Parity.lean#L550) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.positive`](../Statements/Parity.lean#L193) | [proof](../Results/Parity.lean#L561) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.distinct`](../Statements/Parity.lean#L196) | [proof](../Results/Parity.lean#L568) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.scale`](../Statements/Parity.lean#L201) | [proof](../Results/Parity.lean#L575) | `propext` |
| [`FixedSites.affine`](../Statements/Parity.lean#L204) | [proof](../Results/Parity.lean#L581) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.short`](../Statements/Parity.lean#L207) | [proof](../Results/Parity.lean#L589) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.equalMass`](../Statements/Parity.lean#L210) | [proof](../Results/Parity.lean#L593) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.normalizer`](../Statements/Parity.lean#L213) | [proof](../Results/Parity.lean#L597) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.unchanged`](../Statements/Parity.lean#L224) | [proof](../Results/Parity.lean#L616) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.midpoint`](../Statements/Parity.lean#L227) | [proof](../Results/Parity.lean#L625) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.midpointScore`](../Statements/Parity.lean#L235) | [proof](../Results/Parity.lean#L646) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.hidden`](../Statements/Parity.lean#L239) | [proof](../Results/Parity.lean#L658) | `Classical.choice`, `Quot.sound`, `propext` |
| [`FixedSites.threeSites`](../Statements/Parity.lean#L247) | [proof](../Results/Parity.lean#L668) | `Classical.choice`, `Quot.sound`, `propext` |

## Recovery

| Statement | Proof | Axioms |
|---|---|---|
| [`Recovery.threshold`](../Statements/Recovery.lean#L26) | [proof](../Results/Recovery.lean#L26) | none |
| [`Recovery.lowerCuts`](../Statements/Recovery.lean#L30) | [proof](../Results/Recovery.lean#L50) | none |
| [`Recovery.boundOnList`](../Statements/Recovery.lean#L53) | [proof](../Results/Recovery.lean#L76) | `Quot.sound`, `propext` |
| [`Recovery.recovery_iff`](../Statements/Recovery.lean#L55) | [proof](../Results/Recovery.lean#L87) | `Classical.choice`, `Quot.sound`, `propext` |

## Rectangle

| Statement | Proof | Axioms |
|---|---|---|
| [`Rectangle.below`](../Statements/Rectangle.lean#L12) | [proof](../Results/Rectangle.lean#L12) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.invBelow`](../Statements/Rectangle.lean#L14) | [proof](../Results/Rectangle.lean#L19) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.invol`](../Statements/Rectangle.lean#L22) | [proof](../Results/Rectangle.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.unrankAt`](../Statements/Rectangle.lean#L39) | [proof](../Results/Rectangle.lean#L51) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.unrankInj`](../Statements/Rectangle.lean#L41) | [proof](../Results/Rectangle.lean#L54) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.inverse`](../Statements/Rectangle.lean#L47) | [proof](../Results/Rectangle.lean#L76) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.splitQuery`](../Statements/Rectangle.lean#L58) | [proof](../Results/Rectangle.lean#L98) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.capacity`](../Statements/Rectangle.lean#L80) | [proof](../Results/Rectangle.lean#L141) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.rectangle`](../Statements/Rectangle.lean#L82) | [proof](../Results/Rectangle.lean#L154) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.diagonalInj`](../Statements/Rectangle.lean#L89) | [proof](../Results/Rectangle.lean#L174) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.pigeonhole`](../Statements/Rectangle.lean#L94) | [proof](../Results/Rectangle.lean#L184) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Rectangle.adaptiveLower`](../Statements/Rectangle.lean#L98) | [proof](../Results/Rectangle.lean#L204) | `Classical.choice`, `Quot.sound`, `propext` |

## Small

| Statement | Proof | Axioms |
|---|---|---|
| [`BatchC.Small.chooseBounds`](../Statements/Small.lean#L40) | [proof](../Results/Small.lean#L40) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.digitCoeff`](../Statements/Small.lean#L80) | [proof](../Results/Small.lean#L88) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.constP`](../Statements/Small.lean#L85) | [proof](../Results/Small.lean#L108) | `Quot.sound`, `propext` |
| [`BatchC.Small.varP`](../Statements/Small.lean#L87) | [proof](../Results/Small.lean#L111) | `Quot.sound`, `propext` |
| [`BatchC.Small.evalAdd`](../Statements/Small.lean#L94) | [proof](../Results/Small.lean#L119) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.addP`](../Statements/Small.lean#L96) | [proof](../Results/Small.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.evalScale`](../Statements/Small.lean#L99) | [proof](../Results/Small.lean#L135) | `propext` |
| [`BatchC.Small.mulP`](../Statements/Small.lean#L102) | [proof](../Results/Small.lean#L142) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.powP`](../Statements/Small.lean#L105) | [proof](../Results/Small.lean#L155) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.homogP`](../Statements/Small.lean#L107) | [proof](../Results/Small.lean#L160) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.leftP`](../Statements/Small.lean#L109) | [proof](../Results/Small.lean#L168) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.rightP`](../Statements/Small.lean#L111) | [proof](../Results/Small.lean#L170) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.allRootBounds`](../Statements/Small.lean#L113) | [proof](../Results/Small.lean#L174) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.highDigits`](../Statements/Small.lean#L118) | [proof](../Results/Small.lean#L188) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.highZero`](../Statements/Small.lean#L121) | [proof](../Results/Small.lean#L201) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.certificate`](../Statements/Small.lean#L124) | [proof](../Results/Small.lean#L216) | `Classical.choice`, `Quot.sound`, `propext` |
| [`BatchC.Small.n02`](../Statements/Small.lean#L135) | [proof](../Results/Small.lean#L253) | none |
| [`BatchC.Small.n03`](../Statements/Small.lean#L137) | [proof](../Results/Small.lean#L255) | none |
| [`BatchC.Small.n04`](../Statements/Small.lean#L139) | [proof](../Results/Small.lean#L257) | none |
| [`BatchC.Small.n05`](../Statements/Small.lean#L141) | [proof](../Results/Small.lean#L259) | none |
| [`BatchC.Small.n06`](../Statements/Small.lean#L143) | [proof](../Results/Small.lean#L261) | none |
| [`BatchC.Small.n07`](../Statements/Small.lean#L145) | [proof](../Results/Small.lean#L263) | none |
| [`BatchC.Small.n08`](../Statements/Small.lean#L147) | [proof](../Results/Small.lean#L265) | none |
| [`BatchC.Small.n09`](../Statements/Small.lean#L149) | [proof](../Results/Small.lean#L267) | none |
| [`BatchC.Small.n10`](../Statements/Small.lean#L151) | [proof](../Results/Small.lean#L269) | none |
| [`BatchC.Small.n11`](../Statements/Small.lean#L153) | [proof](../Results/Small.lean#L271) | none |
| [`BatchC.Small.n12`](../Statements/Small.lean#L155) | [proof](../Results/Small.lean#L273) | none |
| [`BatchC.Small.n13`](../Statements/Small.lean#L157) | [proof](../Results/Small.lean#L275) | none |
| [`BatchC.Small.n14`](../Statements/Small.lean#L159) | [proof](../Results/Small.lean#L277) | none |
| [`BatchC.Small.n15`](../Statements/Small.lean#L161) | [proof](../Results/Small.lean#L279) | none |
| [`BatchC.Small.n16`](../Statements/Small.lean#L163) | [proof](../Results/Small.lean#L281) | none |
| [`BatchC.Small.n17`](../Statements/Small.lean#L165) | [proof](../Results/Small.lean#L283) | none |
| [`BatchC.Small.n18`](../Statements/Small.lean#L167) | [proof](../Results/Small.lean#L285) | none |
| [`BatchC.Small.n19`](../Statements/Small.lean#L169) | [proof](../Results/Small.lean#L287) | none |
| [`BatchC.Small.n20`](../Statements/Small.lean#L171) | [proof](../Results/Small.lean#L289) | none |
| [`BatchC.Small.n21`](../Statements/Small.lean#L173) | [proof](../Results/Small.lean#L291) | none |
| [`BatchC.Small.n22`](../Statements/Small.lean#L175) | [proof](../Results/Small.lean#L293) | none |
| [`BatchC.Small.n23`](../Statements/Small.lean#L177) | [proof](../Results/Small.lean#L295) | none |
| [`BatchC.Small.n24`](../Statements/Small.lean#L179) | [proof](../Results/Small.lean#L297) | none |
| [`BatchC.Small.n25`](../Statements/Small.lean#L181) | [proof](../Results/Small.lean#L299) | none |
| [`BatchC.Small.n26`](../Statements/Small.lean#L183) | [proof](../Results/Small.lean#L301) | none |
| [`BatchC.Small.n27`](../Statements/Small.lean#L185) | [proof](../Results/Small.lean#L303) | none |
| [`BatchC.Small.n28`](../Statements/Small.lean#L187) | [proof](../Results/Small.lean#L305) | none |
| [`BatchC.Small.n29`](../Statements/Small.lean#L189) | [proof](../Results/Small.lean#L307) | none |
| [`BatchC.Small.n30`](../Statements/Small.lean#L191) | [proof](../Results/Small.lean#L309) | none |
| [`BatchC.Small.n31`](../Statements/Small.lean#L193) | [proof](../Results/Small.lean#L311) | none |
| [`BatchC.Small.n32`](../Statements/Small.lean#L195) | [proof](../Results/Small.lean#L313) | none |
| [`BatchC.Small.n33`](../Statements/Small.lean#L197) | [proof](../Results/Small.lean#L315) | none |
| [`BatchC.Small.n34`](../Statements/Small.lean#L199) | [proof](../Results/Small.lean#L317) | none |
| [`BatchC.Small.n35`](../Statements/Small.lean#L201) | [proof](../Results/Small.lean#L319) | none |
| [`BatchC.Small.n36`](../Statements/Small.lean#L203) | [proof](../Results/Small.lean#L321) | none |
| [`BatchC.Small.n37`](../Statements/Small.lean#L205) | [proof](../Results/Small.lean#L323) | none |
| [`BatchC.Small.n38`](../Statements/Small.lean#L207) | [proof](../Results/Small.lean#L325) | none |
| [`BatchC.Small.n39`](../Statements/Small.lean#L209) | [proof](../Results/Small.lean#L327) | none |
| [`BatchC.Small.n40`](../Statements/Small.lean#L211) | [proof](../Results/Small.lean#L329) | none |
| [`BatchC.Small.n41`](../Statements/Small.lean#L213) | [proof](../Results/Small.lean#L331) | none |
| [`BatchC.Small.n42`](../Statements/Small.lean#L215) | [proof](../Results/Small.lean#L333) | none |
| [`BatchC.Small.n43`](../Statements/Small.lean#L217) | [proof](../Results/Small.lean#L335) | none |
| [`BatchC.Small.n44`](../Statements/Small.lean#L219) | [proof](../Results/Small.lean#L337) | none |
| [`BatchC.Small.n45`](../Statements/Small.lean#L221) | [proof](../Results/Small.lean#L339) | none |
| [`BatchC.Small.n46`](../Statements/Small.lean#L223) | [proof](../Results/Small.lean#L341) | none |
| [`BatchC.Small.n47`](../Statements/Small.lean#L225) | [proof](../Results/Small.lean#L343) | none |
| [`BatchC.Small.n48`](../Statements/Small.lean#L227) | [proof](../Results/Small.lean#L345) | none |
| [`BatchC.Small.n49`](../Statements/Small.lean#L229) | [proof](../Results/Small.lean#L347) | none |
| [`BatchC.Small.n50`](../Statements/Small.lean#L231) | [proof](../Results/Small.lean#L349) | none |
| [`BatchC.Small.n51`](../Statements/Small.lean#L233) | [proof](../Results/Small.lean#L351) | none |
| [`BatchC.Small.n52`](../Statements/Small.lean#L235) | [proof](../Results/Small.lean#L353) | none |
| [`BatchC.Small.n53`](../Statements/Small.lean#L237) | [proof](../Results/Small.lean#L355) | none |
| [`BatchC.Small.n54`](../Statements/Small.lean#L239) | [proof](../Results/Small.lean#L357) | none |
| [`BatchC.Small.n55`](../Statements/Small.lean#L241) | [proof](../Results/Small.lean#L359) | none |
| [`BatchC.Small.n56`](../Statements/Small.lean#L243) | [proof](../Results/Small.lean#L361) | none |
| [`BatchC.Small.n57`](../Statements/Small.lean#L245) | [proof](../Results/Small.lean#L363) | none |
| [`BatchC.Small.n58`](../Statements/Small.lean#L247) | [proof](../Results/Small.lean#L365) | none |
| [`BatchC.Small.n59`](../Statements/Small.lean#L249) | [proof](../Results/Small.lean#L367) | none |
| [`BatchC.Small.n60`](../Statements/Small.lean#L251) | [proof](../Results/Small.lean#L369) | none |
| [`BatchC.Small.n61`](../Statements/Small.lean#L253) | [proof](../Results/Small.lean#L371) | none |
| [`BatchC.Small.n62`](../Statements/Small.lean#L255) | [proof](../Results/Small.lean#L373) | none |
| [`BatchC.Small.n63`](../Statements/Small.lean#L257) | [proof](../Results/Small.lean#L375) | none |
| [`BatchC.Small.n64`](../Statements/Small.lean#L259) | [proof](../Results/Small.lean#L377) | none |
| [`BatchC.Small.n65`](../Statements/Small.lean#L261) | [proof](../Results/Small.lean#L379) | none |
| [`BatchC.Small.n66`](../Statements/Small.lean#L263) | [proof](../Results/Small.lean#L381) | none |
| [`BatchC.Small.n67`](../Statements/Small.lean#L265) | [proof](../Results/Small.lean#L383) | none |
| [`BatchC.Small.n68`](../Statements/Small.lean#L267) | [proof](../Results/Small.lean#L385) | none |
| [`BatchC.Small.n69`](../Statements/Small.lean#L269) | [proof](../Results/Small.lean#L387) | none |
| [`BatchC.Small.n70`](../Statements/Small.lean#L271) | [proof](../Results/Small.lean#L389) | none |
| [`BatchC.Small.n71`](../Statements/Small.lean#L273) | [proof](../Results/Small.lean#L391) | none |
| [`BatchC.Small.n72`](../Statements/Small.lean#L275) | [proof](../Results/Small.lean#L393) | none |
| [`BatchC.Small.n73`](../Statements/Small.lean#L277) | [proof](../Results/Small.lean#L395) | none |
| [`BatchC.Small.n74`](../Statements/Small.lean#L279) | [proof](../Results/Small.lean#L397) | none |
| [`BatchC.Small.n75`](../Statements/Small.lean#L281) | [proof](../Results/Small.lean#L399) | none |
| [`BatchC.Small.n76`](../Statements/Small.lean#L283) | [proof](../Results/Small.lean#L401) | none |
| [`BatchC.Small.n77`](../Statements/Small.lean#L285) | [proof](../Results/Small.lean#L403) | none |
| [`BatchC.Small.n78`](../Statements/Small.lean#L287) | [proof](../Results/Small.lean#L405) | none |
| [`BatchC.Small.n79`](../Statements/Small.lean#L289) | [proof](../Results/Small.lean#L407) | none |
| [`BatchC.Small.n80`](../Statements/Small.lean#L291) | [proof](../Results/Small.lean#L409) | none |
| [`BatchC.Small.n81`](../Statements/Small.lean#L293) | [proof](../Results/Small.lean#L411) | none |
| [`BatchC.Small.n82`](../Statements/Small.lean#L295) | [proof](../Results/Small.lean#L413) | none |
| [`BatchC.Small.n83`](../Statements/Small.lean#L297) | [proof](../Results/Small.lean#L415) | none |
| [`BatchC.Small.n84`](../Statements/Small.lean#L299) | [proof](../Results/Small.lean#L417) | none |
| [`BatchC.Small.n85`](../Statements/Small.lean#L301) | [proof](../Results/Small.lean#L419) | none |
| [`BatchC.Small.n86`](../Statements/Small.lean#L303) | [proof](../Results/Small.lean#L421) | none |
| [`BatchC.Small.n87`](../Statements/Small.lean#L305) | [proof](../Results/Small.lean#L423) | none |
| [`BatchC.Small.n88`](../Statements/Small.lean#L307) | [proof](../Results/Small.lean#L425) | none |
| [`BatchC.Small.n89`](../Statements/Small.lean#L309) | [proof](../Results/Small.lean#L427) | none |
| [`BatchC.Small.n90`](../Statements/Small.lean#L311) | [proof](../Results/Small.lean#L429) | none |
| [`BatchC.Small.n91`](../Statements/Small.lean#L313) | [proof](../Results/Small.lean#L431) | none |
| [`BatchC.Small.n92`](../Statements/Small.lean#L315) | [proof](../Results/Small.lean#L433) | none |
| [`BatchC.Small.n93`](../Statements/Small.lean#L317) | [proof](../Results/Small.lean#L435) | none |
| [`BatchC.Small.n94`](../Statements/Small.lean#L319) | [proof](../Results/Small.lean#L437) | none |
| [`BatchC.Small.n95`](../Statements/Small.lean#L321) | [proof](../Results/Small.lean#L439) | none |
| [`BatchC.Small.n96`](../Statements/Small.lean#L323) | [proof](../Results/Small.lean#L441) | none |
| [`BatchC.Small.n97`](../Statements/Small.lean#L325) | [proof](../Results/Small.lean#L443) | none |
| [`BatchC.Small.n98`](../Statements/Small.lean#L327) | [proof](../Results/Small.lean#L445) | none |
| [`BatchC.Small.n99`](../Statements/Small.lean#L329) | [proof](../Results/Small.lean#L447) | none |
| [`BatchC.Small.smallSizes`](../Statements/Small.lean#L331) | [proof](../Results/Small.lean#L449) | `Classical.choice`, `Quot.sound`, `propext` |

## Bernstein

| Statement | Proof | Axioms |
|---|---|---|
| [`Bernstein.ext`](../Statements/Bernstein.lean#L10) | [proof](../Results/Bernstein.lean#L10) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.linear`](../Statements/Bernstein.lean#L13) | [proof](../Results/Bernstein.lean#L18) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.add`](../Statements/Bernstein.lean#L16) | [proof](../Results/Bernstein.lean#L28) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.dbl`](../Statements/Bernstein.lean#L19) | [proof](../Results/Bernstein.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.leftValue`](../Statements/Bernstein.lean#L24) | [proof](../Results/Bernstein.lean#L39) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.reversed`](../Statements/Bernstein.lean#L30) | [proof](../Results/Bernstein.lean#L60) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.rightValue`](../Statements/Bernstein.lean#L33) | [proof](../Results/Bernstein.lean#L73) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.hom`](../Statements/Bernstein.lean#L36) | [proof](../Results/Bernstein.lean#L77) | `propext` |
| [`Bernstein.nonneg`](../Statements/Bernstein.lean#L42) | [proof](../Results/Bernstein.lean#L89) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.split`](../Statements/Bernstein.lean#L45) | [proof](../Results/Bernstein.lean#L99) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.scalarEv`](../Statements/Bernstein.lean#L52) | [proof](../Results/Bernstein.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.commute`](../Statements/Bernstein.lean#L55) | [proof](../Results/Bernstein.lean#L124) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.leftSlice`](../Statements/Bernstein.lean#L76) | [proof](../Results/Bernstein.lean#L154) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.rightSlice`](../Statements/Bernstein.lean#L79) | [proof](../Results/Bernstein.lean#L163) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.rotateValue`](../Statements/Bernstein.lean#L82) | [proof](../Results/Bernstein.lean#L169) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Bernstein.cubeSound`](../Statements/Bernstein.lean#L85) | [proof](../Results/Bernstein.lean#L177) | `Classical.choice`, `Quot.sound`, `propext` |

## Photon

| Statement | Proof | Axioms |
|---|---|---|
| [`PhotonInterval.recurrence`](../Statements/Photon.lean#L35) | [proof](../Results/Photon.lean#L35) | none |
| [`PhotonInterval.minima`](../Statements/Photon.lean#L50) | [proof](../Results/Photon.lean#L52) | `Classical.choice`, `Quot.sound`, `propext` |
| [`PhotonInterval.positive`](../Statements/Photon.lean#L62) | [proof](../Results/Photon.lean#L65) | `Classical.choice`, `Quot.sound`, `propext` |
| [`PhotonInterval.intervalSigns`](../Statements/Photon.lean#L66) | [proof](../Results/Photon.lean#L93) | `Classical.choice`, `Quot.sound`, `propext` |

## Six

| Statement | Proof | Axioms |
|---|---|---|
| [`Six.adPrior`](../Statements/Six.lean#L44) | [proof](../Results/Six.lean#L44) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.mixPrior`](../Statements/Six.lean#L46) | [proof](../Results/Six.lean#L45) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.dominate`](../Statements/Six.lean#L88) | [proof](../Results/Six.lean#L87) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.cap`](../Statements/Six.lean#L99) | [proof](../Results/Six.lean#L105) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.mixtureBound`](../Statements/Six.lean#L112) | [proof](../Results/Six.lean#L135) | `Quot.sound`, `propext` |
| [`Six.merge0`](../Statements/Six.lean#L114) | [proof](../Results/Six.lean#L141) | `propext` |
| [`Six.merge1`](../Statements/Six.lean#L119) | [proof](../Results/Six.lean#L148) | `propext` |
| [`Six.merge2`](../Statements/Six.lean#L125) | [proof](../Results/Six.lean#L156) | `propext` |
| [`Six.merge3`](../Statements/Six.lean#L132) | [proof](../Results/Six.lean#L165) | `propext` |
| [`Six.merge4`](../Statements/Six.lean#L140) | [proof](../Results/Six.lean#L175) | `propext` |
| [`Six.merge5`](../Statements/Six.lean#L149) | [proof](../Results/Six.lean#L186) | `propext` |
| [`Six.node0`](../Statements/Six.lean#L159) | [proof](../Results/Six.lean#L198) | none |
| [`Six.node1`](../Statements/Six.lean#L161) | [proof](../Results/Six.lean#L201) | none |
| [`Six.node2`](../Statements/Six.lean#L163) | [proof](../Results/Six.lean#L204) | none |
| [`Six.node3`](../Statements/Six.lean#L165) | [proof](../Results/Six.lean#L207) | none |
| [`Six.node4`](../Statements/Six.lean#L167) | [proof](../Results/Six.lean#L210) | `propext` |
| [`Six.node5`](../Statements/Six.lean#L169) | [proof](../Results/Six.lean#L213) | none |
| [`Six.node6`](../Statements/Six.lean#L171) | [proof](../Results/Six.lean#L216) | none |
| [`Six.node7`](../Statements/Six.lean#L173) | [proof](../Results/Six.lean#L219) | none |
| [`Six.node8`](../Statements/Six.lean#L175) | [proof](../Results/Six.lean#L222) | `propext` |
| [`Six.node9`](../Statements/Six.lean#L177) | [proof](../Results/Six.lean#L225) | none |
| [`Six.node10`](../Statements/Six.lean#L179) | [proof](../Results/Six.lean#L228) | none |
| [`Six.node11`](../Statements/Six.lean#L181) | [proof](../Results/Six.lean#L231) | none |
| [`Six.node12`](../Statements/Six.lean#L183) | [proof](../Results/Six.lean#L234) | none |
| [`Six.node13`](../Statements/Six.lean#L185) | [proof](../Results/Six.lean#L237) | `propext` |
| [`Six.node14`](../Statements/Six.lean#L187) | [proof](../Results/Six.lean#L240) | none |
| [`Six.node15`](../Statements/Six.lean#L189) | [proof](../Results/Six.lean#L243) | none |
| [`Six.node16`](../Statements/Six.lean#L191) | [proof](../Results/Six.lean#L246) | `propext` |
| [`Six.node17`](../Statements/Six.lean#L193) | [proof](../Results/Six.lean#L249) | `propext` |
| [`Six.node18`](../Statements/Six.lean#L195) | [proof](../Results/Six.lean#L252) | none |
| [`Six.node19`](../Statements/Six.lean#L197) | [proof](../Results/Six.lean#L255) | none |
| [`Six.node20`](../Statements/Six.lean#L199) | [proof](../Results/Six.lean#L258) | none |
| [`Six.node21`](../Statements/Six.lean#L201) | [proof](../Results/Six.lean#L261) | `propext` |
| [`Six.node22`](../Statements/Six.lean#L203) | [proof](../Results/Six.lean#L264) | none |
| [`Six.node23`](../Statements/Six.lean#L205) | [proof](../Results/Six.lean#L267) | none |
| [`Six.node24`](../Statements/Six.lean#L207) | [proof](../Results/Six.lean#L270) | none |
| [`Six.node25`](../Statements/Six.lean#L209) | [proof](../Results/Six.lean#L273) | none |
| [`Six.node26`](../Statements/Six.lean#L211) | [proof](../Results/Six.lean#L276) | `propext` |
| [`Six.node27`](../Statements/Six.lean#L213) | [proof](../Results/Six.lean#L279) | none |
| [`Six.node28`](../Statements/Six.lean#L215) | [proof](../Results/Six.lean#L282) | none |
| [`Six.node29`](../Statements/Six.lean#L217) | [proof](../Results/Six.lean#L285) | `propext` |
| [`Six.node30`](../Statements/Six.lean#L219) | [proof](../Results/Six.lean#L288) | `propext` |
| [`Six.node31`](../Statements/Six.lean#L221) | [proof](../Results/Six.lean#L291) | none |
| [`Six.node32`](../Statements/Six.lean#L223) | [proof](../Results/Six.lean#L294) | none |
| [`Six.node33`](../Statements/Six.lean#L225) | [proof](../Results/Six.lean#L297) | none |
| [`Six.node34`](../Statements/Six.lean#L227) | [proof](../Results/Six.lean#L300) | none |
| [`Six.node35`](../Statements/Six.lean#L229) | [proof](../Results/Six.lean#L303) | `propext` |
| [`Six.node36`](../Statements/Six.lean#L231) | [proof](../Results/Six.lean#L306) | none |
| [`Six.node37`](../Statements/Six.lean#L233) | [proof](../Results/Six.lean#L309) | none |
| [`Six.node38`](../Statements/Six.lean#L235) | [proof](../Results/Six.lean#L312) | none |
| [`Six.node39`](../Statements/Six.lean#L237) | [proof](../Results/Six.lean#L315) | `propext` |
| [`Six.node40`](../Statements/Six.lean#L239) | [proof](../Results/Six.lean#L318) | none |
| [`Six.node41`](../Statements/Six.lean#L241) | [proof](../Results/Six.lean#L321) | none |
| [`Six.node42`](../Statements/Six.lean#L243) | [proof](../Results/Six.lean#L324) | `propext` |
| [`Six.node43`](../Statements/Six.lean#L245) | [proof](../Results/Six.lean#L327) | none |
| [`Six.node44`](../Statements/Six.lean#L247) | [proof](../Results/Six.lean#L330) | none |
| [`Six.node45`](../Statements/Six.lean#L249) | [proof](../Results/Six.lean#L333) | `propext` |
| [`Six.node46`](../Statements/Six.lean#L251) | [proof](../Results/Six.lean#L336) | `propext` |
| [`Six.node47`](../Statements/Six.lean#L253) | [proof](../Results/Six.lean#L339) | none |
| [`Six.node48`](../Statements/Six.lean#L255) | [proof](../Results/Six.lean#L342) | none |
| [`Six.node49`](../Statements/Six.lean#L257) | [proof](../Results/Six.lean#L345) | `propext` |
| [`Six.node50`](../Statements/Six.lean#L259) | [proof](../Results/Six.lean#L348) | none |
| [`Six.node51`](../Statements/Six.lean#L261) | [proof](../Results/Six.lean#L351) | `propext` |
| [`Six.node52`](../Statements/Six.lean#L263) | [proof](../Results/Six.lean#L354) | `propext` |
| [`Six.node53`](../Statements/Six.lean#L265) | [proof](../Results/Six.lean#L357) | `propext` |
| [`Six.node54`](../Statements/Six.lean#L267) | [proof](../Results/Six.lean#L360) | none |
| [`Six.node55`](../Statements/Six.lean#L269) | [proof](../Results/Six.lean#L363) | none |
| [`Six.node56`](../Statements/Six.lean#L271) | [proof](../Results/Six.lean#L366) | none |
| [`Six.node57`](../Statements/Six.lean#L273) | [proof](../Results/Six.lean#L369) | `propext` |
| [`Six.node58`](../Statements/Six.lean#L275) | [proof](../Results/Six.lean#L372) | none |
| [`Six.node59`](../Statements/Six.lean#L277) | [proof](../Results/Six.lean#L375) | none |
| [`Six.node60`](../Statements/Six.lean#L279) | [proof](../Results/Six.lean#L378) | none |
| [`Six.node61`](../Statements/Six.lean#L281) | [proof](../Results/Six.lean#L381) | none |
| [`Six.node62`](../Statements/Six.lean#L283) | [proof](../Results/Six.lean#L384) | `propext` |
| [`Six.node63`](../Statements/Six.lean#L285) | [proof](../Results/Six.lean#L387) | none |
| [`Six.node64`](../Statements/Six.lean#L287) | [proof](../Results/Six.lean#L390) | none |
| [`Six.node65`](../Statements/Six.lean#L289) | [proof](../Results/Six.lean#L393) | `propext` |
| [`Six.node66`](../Statements/Six.lean#L291) | [proof](../Results/Six.lean#L396) | `propext` |
| [`Six.node67`](../Statements/Six.lean#L293) | [proof](../Results/Six.lean#L399) | none |
| [`Six.node68`](../Statements/Six.lean#L295) | [proof](../Results/Six.lean#L402) | none |
| [`Six.node69`](../Statements/Six.lean#L297) | [proof](../Results/Six.lean#L405) | none |
| [`Six.node70`](../Statements/Six.lean#L299) | [proof](../Results/Six.lean#L408) | `propext` |
| [`Six.node71`](../Statements/Six.lean#L301) | [proof](../Results/Six.lean#L411) | none |
| [`Six.node72`](../Statements/Six.lean#L303) | [proof](../Results/Six.lean#L414) | none |
| [`Six.node73`](../Statements/Six.lean#L305) | [proof](../Results/Six.lean#L417) | none |
| [`Six.node74`](../Statements/Six.lean#L307) | [proof](../Results/Six.lean#L420) | `propext` |
| [`Six.node75`](../Statements/Six.lean#L309) | [proof](../Results/Six.lean#L423) | none |
| [`Six.node76`](../Statements/Six.lean#L311) | [proof](../Results/Six.lean#L426) | none |
| [`Six.node77`](../Statements/Six.lean#L313) | [proof](../Results/Six.lean#L429) | `propext` |
| [`Six.node78`](../Statements/Six.lean#L315) | [proof](../Results/Six.lean#L432) | none |
| [`Six.node79`](../Statements/Six.lean#L317) | [proof](../Results/Six.lean#L435) | none |
| [`Six.node80`](../Statements/Six.lean#L319) | [proof](../Results/Six.lean#L438) | `propext` |
| [`Six.node81`](../Statements/Six.lean#L321) | [proof](../Results/Six.lean#L441) | `propext` |
| [`Six.node82`](../Statements/Six.lean#L323) | [proof](../Results/Six.lean#L444) | none |
| [`Six.node83`](../Statements/Six.lean#L325) | [proof](../Results/Six.lean#L447) | none |
| [`Six.node84`](../Statements/Six.lean#L327) | [proof](../Results/Six.lean#L450) | `propext` |
| [`Six.node85`](../Statements/Six.lean#L329) | [proof](../Results/Six.lean#L453) | none |
| [`Six.node86`](../Statements/Six.lean#L331) | [proof](../Results/Six.lean#L456) | `propext` |
| [`Six.node87`](../Statements/Six.lean#L333) | [proof](../Results/Six.lean#L459) | `propext` |
| [`Six.node88`](../Statements/Six.lean#L335) | [proof](../Results/Six.lean#L462) | `propext` |
| [`Six.node89`](../Statements/Six.lean#L337) | [proof](../Results/Six.lean#L465) | none |
| [`Six.node90`](../Statements/Six.lean#L339) | [proof](../Results/Six.lean#L468) | none |
| [`Six.node91`](../Statements/Six.lean#L341) | [proof](../Results/Six.lean#L471) | none |
| [`Six.node92`](../Statements/Six.lean#L343) | [proof](../Results/Six.lean#L474) | none |
| [`Six.node93`](../Statements/Six.lean#L345) | [proof](../Results/Six.lean#L477) | `propext` |
| [`Six.node94`](../Statements/Six.lean#L347) | [proof](../Results/Six.lean#L480) | none |
| [`Six.node95`](../Statements/Six.lean#L349) | [proof](../Results/Six.lean#L483) | none |
| [`Six.node96`](../Statements/Six.lean#L351) | [proof](../Results/Six.lean#L486) | `propext` |
| [`Six.node97`](../Statements/Six.lean#L353) | [proof](../Results/Six.lean#L489) | `propext` |
| [`Six.node98`](../Statements/Six.lean#L355) | [proof](../Results/Six.lean#L492) | none |
| [`Six.node99`](../Statements/Six.lean#L357) | [proof](../Results/Six.lean#L495) | none |
| [`Six.node100`](../Statements/Six.lean#L359) | [proof](../Results/Six.lean#L498) | none |
| [`Six.node101`](../Statements/Six.lean#L361) | [proof](../Results/Six.lean#L501) | `propext` |
| [`Six.node102`](../Statements/Six.lean#L363) | [proof](../Results/Six.lean#L504) | none |
| [`Six.node103`](../Statements/Six.lean#L365) | [proof](../Results/Six.lean#L507) | none |
| [`Six.node104`](../Statements/Six.lean#L367) | [proof](../Results/Six.lean#L510) | none |
| [`Six.node105`](../Statements/Six.lean#L369) | [proof](../Results/Six.lean#L513) | `propext` |
| [`Six.node106`](../Statements/Six.lean#L371) | [proof](../Results/Six.lean#L516) | none |
| [`Six.node107`](../Statements/Six.lean#L373) | [proof](../Results/Six.lean#L519) | none |
| [`Six.node108`](../Statements/Six.lean#L375) | [proof](../Results/Six.lean#L522) | `propext` |
| [`Six.node109`](../Statements/Six.lean#L377) | [proof](../Results/Six.lean#L525) | `propext` |
| [`Six.node110`](../Statements/Six.lean#L379) | [proof](../Results/Six.lean#L528) | none |
| [`Six.node111`](../Statements/Six.lean#L381) | [proof](../Results/Six.lean#L531) | none |
| [`Six.node112`](../Statements/Six.lean#L383) | [proof](../Results/Six.lean#L534) | `propext` |
| [`Six.node113`](../Statements/Six.lean#L385) | [proof](../Results/Six.lean#L537) | none |
| [`Six.node114`](../Statements/Six.lean#L387) | [proof](../Results/Six.lean#L540) | none |
| [`Six.node115`](../Statements/Six.lean#L389) | [proof](../Results/Six.lean#L543) | `propext` |
| [`Six.node116`](../Statements/Six.lean#L391) | [proof](../Results/Six.lean#L546) | `propext` |
| [`Six.node117`](../Statements/Six.lean#L393) | [proof](../Results/Six.lean#L549) | none |
| [`Six.node118`](../Statements/Six.lean#L395) | [proof](../Results/Six.lean#L552) | none |
| [`Six.node119`](../Statements/Six.lean#L397) | [proof](../Results/Six.lean#L555) | `propext` |
| [`Six.node120`](../Statements/Six.lean#L399) | [proof](../Results/Six.lean#L558) | none |
| [`Six.node121`](../Statements/Six.lean#L401) | [proof](../Results/Six.lean#L561) | `propext` |
| [`Six.node122`](../Statements/Six.lean#L403) | [proof](../Results/Six.lean#L564) | `propext` |
| [`Six.node123`](../Statements/Six.lean#L405) | [proof](../Results/Six.lean#L567) | `propext` |
| [`Six.node124`](../Statements/Six.lean#L407) | [proof](../Results/Six.lean#L570) | none |
| [`Six.node125`](../Statements/Six.lean#L409) | [proof](../Results/Six.lean#L573) | none |
| [`Six.node126`](../Statements/Six.lean#L411) | [proof](../Results/Six.lean#L576) | `propext` |
| [`Six.node127`](../Statements/Six.lean#L413) | [proof](../Results/Six.lean#L579) | none |
| [`Six.node128`](../Statements/Six.lean#L415) | [proof](../Results/Six.lean#L582) | none |
| [`Six.node129`](../Statements/Six.lean#L417) | [proof](../Results/Six.lean#L585) | `propext` |
| [`Six.node130`](../Statements/Six.lean#L419) | [proof](../Results/Six.lean#L588) | `propext` |
| [`Six.node131`](../Statements/Six.lean#L421) | [proof](../Results/Six.lean#L591) | none |
| [`Six.node132`](../Statements/Six.lean#L423) | [proof](../Results/Six.lean#L594) | `propext` |
| [`Six.node133`](../Statements/Six.lean#L425) | [proof](../Results/Six.lean#L597) | `propext` |
| [`Six.node134`](../Statements/Six.lean#L427) | [proof](../Results/Six.lean#L600) | `propext` |
| [`Six.node135`](../Statements/Six.lean#L429) | [proof](../Results/Six.lean#L603) | `propext` |
| [`Six.node136`](../Statements/Six.lean#L431) | [proof](../Results/Six.lean#L606) | none |
| [`Six.node137`](../Statements/Six.lean#L433) | [proof](../Results/Six.lean#L609) | none |
| [`Six.node138`](../Statements/Six.lean#L435) | [proof](../Results/Six.lean#L612) | none |
| [`Six.node139`](../Statements/Six.lean#L437) | [proof](../Results/Six.lean#L615) | `propext` |
| [`Six.node140`](../Statements/Six.lean#L439) | [proof](../Results/Six.lean#L618) | none |
| [`Six.node141`](../Statements/Six.lean#L441) | [proof](../Results/Six.lean#L621) | none |
| [`Six.node142`](../Statements/Six.lean#L443) | [proof](../Results/Six.lean#L624) | none |
| [`Six.node143`](../Statements/Six.lean#L445) | [proof](../Results/Six.lean#L627) | `propext` |
| [`Six.node144`](../Statements/Six.lean#L447) | [proof](../Results/Six.lean#L630) | none |
| [`Six.node145`](../Statements/Six.lean#L449) | [proof](../Results/Six.lean#L633) | none |
| [`Six.node146`](../Statements/Six.lean#L451) | [proof](../Results/Six.lean#L636) | `propext` |
| [`Six.node147`](../Statements/Six.lean#L453) | [proof](../Results/Six.lean#L639) | `propext` |
| [`Six.node148`](../Statements/Six.lean#L455) | [proof](../Results/Six.lean#L642) | none |
| [`Six.node149`](../Statements/Six.lean#L457) | [proof](../Results/Six.lean#L645) | none |
| [`Six.node150`](../Statements/Six.lean#L459) | [proof](../Results/Six.lean#L648) | none |
| [`Six.node151`](../Statements/Six.lean#L461) | [proof](../Results/Six.lean#L651) | `propext` |
| [`Six.node152`](../Statements/Six.lean#L463) | [proof](../Results/Six.lean#L654) | none |
| [`Six.node153`](../Statements/Six.lean#L465) | [proof](../Results/Six.lean#L657) | none |
| [`Six.node154`](../Statements/Six.lean#L467) | [proof](../Results/Six.lean#L660) | `propext` |
| [`Six.node155`](../Statements/Six.lean#L469) | [proof](../Results/Six.lean#L663) | none |
| [`Six.node156`](../Statements/Six.lean#L471) | [proof](../Results/Six.lean#L666) | none |
| [`Six.node157`](../Statements/Six.lean#L473) | [proof](../Results/Six.lean#L669) | `propext` |
| [`Six.node158`](../Statements/Six.lean#L475) | [proof](../Results/Six.lean#L672) | `propext` |
| [`Six.node159`](../Statements/Six.lean#L477) | [proof](../Results/Six.lean#L675) | none |
| [`Six.node160`](../Statements/Six.lean#L479) | [proof](../Results/Six.lean#L678) | none |
| [`Six.node161`](../Statements/Six.lean#L481) | [proof](../Results/Six.lean#L681) | `propext` |
| [`Six.node162`](../Statements/Six.lean#L483) | [proof](../Results/Six.lean#L684) | none |
| [`Six.node163`](../Statements/Six.lean#L485) | [proof](../Results/Six.lean#L687) | `propext` |
| [`Six.node164`](../Statements/Six.lean#L487) | [proof](../Results/Six.lean#L690) | `propext` |
| [`Six.node165`](../Statements/Six.lean#L489) | [proof](../Results/Six.lean#L693) | `propext` |
| [`Six.node166`](../Statements/Six.lean#L491) | [proof](../Results/Six.lean#L696) | none |
| [`Six.node167`](../Statements/Six.lean#L493) | [proof](../Results/Six.lean#L699) | none |
| [`Six.node168`](../Statements/Six.lean#L495) | [proof](../Results/Six.lean#L702) | none |
| [`Six.node169`](../Statements/Six.lean#L497) | [proof](../Results/Six.lean#L705) | `propext` |
| [`Six.node170`](../Statements/Six.lean#L499) | [proof](../Results/Six.lean#L708) | none |
| [`Six.node171`](../Statements/Six.lean#L501) | [proof](../Results/Six.lean#L711) | none |
| [`Six.node172`](../Statements/Six.lean#L503) | [proof](../Results/Six.lean#L714) | `propext` |
| [`Six.node173`](../Statements/Six.lean#L505) | [proof](../Results/Six.lean#L717) | `propext` |
| [`Six.node174`](../Statements/Six.lean#L507) | [proof](../Results/Six.lean#L720) | none |
| [`Six.node175`](../Statements/Six.lean#L509) | [proof](../Results/Six.lean#L723) | none |
| [`Six.node176`](../Statements/Six.lean#L511) | [proof](../Results/Six.lean#L726) | `propext` |
| [`Six.node177`](../Statements/Six.lean#L513) | [proof](../Results/Six.lean#L729) | none |
| [`Six.node178`](../Statements/Six.lean#L515) | [proof](../Results/Six.lean#L732) | none |
| [`Six.node179`](../Statements/Six.lean#L517) | [proof](../Results/Six.lean#L735) | `propext` |
| [`Six.node180`](../Statements/Six.lean#L519) | [proof](../Results/Six.lean#L738) | `propext` |
| [`Six.node181`](../Statements/Six.lean#L521) | [proof](../Results/Six.lean#L741) | none |
| [`Six.node182`](../Statements/Six.lean#L523) | [proof](../Results/Six.lean#L744) | none |
| [`Six.node183`](../Statements/Six.lean#L525) | [proof](../Results/Six.lean#L747) | `propext` |
| [`Six.node184`](../Statements/Six.lean#L527) | [proof](../Results/Six.lean#L750) | none |
| [`Six.node185`](../Statements/Six.lean#L529) | [proof](../Results/Six.lean#L753) | `propext` |
| [`Six.node186`](../Statements/Six.lean#L531) | [proof](../Results/Six.lean#L756) | `propext` |
| [`Six.node187`](../Statements/Six.lean#L533) | [proof](../Results/Six.lean#L759) | `propext` |
| [`Six.node188`](../Statements/Six.lean#L535) | [proof](../Results/Six.lean#L762) | none |
| [`Six.node189`](../Statements/Six.lean#L537) | [proof](../Results/Six.lean#L765) | none |
| [`Six.node190`](../Statements/Six.lean#L539) | [proof](../Results/Six.lean#L768) | `propext` |
| [`Six.node191`](../Statements/Six.lean#L541) | [proof](../Results/Six.lean#L771) | none |
| [`Six.node192`](../Statements/Six.lean#L543) | [proof](../Results/Six.lean#L774) | none |
| [`Six.node193`](../Statements/Six.lean#L545) | [proof](../Results/Six.lean#L777) | `propext` |
| [`Six.node194`](../Statements/Six.lean#L547) | [proof](../Results/Six.lean#L780) | `propext` |
| [`Six.node195`](../Statements/Six.lean#L549) | [proof](../Results/Six.lean#L783) | none |
| [`Six.node196`](../Statements/Six.lean#L551) | [proof](../Results/Six.lean#L786) | `propext` |
| [`Six.node197`](../Statements/Six.lean#L553) | [proof](../Results/Six.lean#L789) | `propext` |
| [`Six.node198`](../Statements/Six.lean#L555) | [proof](../Results/Six.lean#L792) | `propext` |
| [`Six.node199`](../Statements/Six.lean#L557) | [proof](../Results/Six.lean#L795) | `propext` |
| [`Six.node200`](../Statements/Six.lean#L559) | [proof](../Results/Six.lean#L798) | none |
| [`Six.node201`](../Statements/Six.lean#L561) | [proof](../Results/Six.lean#L801) | none |
| [`Six.node202`](../Statements/Six.lean#L563) | [proof](../Results/Six.lean#L804) | `propext` |
| [`Six.node203`](../Statements/Six.lean#L565) | [proof](../Results/Six.lean#L807) | none |
| [`Six.node204`](../Statements/Six.lean#L567) | [proof](../Results/Six.lean#L810) | none |
| [`Six.node205`](../Statements/Six.lean#L569) | [proof](../Results/Six.lean#L813) | `propext` |
| [`Six.node206`](../Statements/Six.lean#L571) | [proof](../Results/Six.lean#L816) | `propext` |
| [`Six.node207`](../Statements/Six.lean#L573) | [proof](../Results/Six.lean#L819) | none |
| [`Six.node208`](../Statements/Six.lean#L575) | [proof](../Results/Six.lean#L822) | none |
| [`Six.node209`](../Statements/Six.lean#L577) | [proof](../Results/Six.lean#L825) | `propext` |
| [`Six.node210`](../Statements/Six.lean#L579) | [proof](../Results/Six.lean#L828) | none |
| [`Six.node211`](../Statements/Six.lean#L581) | [proof](../Results/Six.lean#L831) | `propext` |
| [`Six.node212`](../Statements/Six.lean#L583) | [proof](../Results/Six.lean#L834) | `propext` |
| [`Six.node213`](../Statements/Six.lean#L585) | [proof](../Results/Six.lean#L837) | `propext` |
| [`Six.node214`](../Statements/Six.lean#L587) | [proof](../Results/Six.lean#L840) | none |
| [`Six.node215`](../Statements/Six.lean#L589) | [proof](../Results/Six.lean#L843) | none |
| [`Six.node216`](../Statements/Six.lean#L591) | [proof](../Results/Six.lean#L846) | `propext` |
| [`Six.node217`](../Statements/Six.lean#L593) | [proof](../Results/Six.lean#L849) | none |
| [`Six.node218`](../Statements/Six.lean#L595) | [proof](../Results/Six.lean#L852) | none |
| [`Six.node219`](../Statements/Six.lean#L597) | [proof](../Results/Six.lean#L855) | `propext` |
| [`Six.node220`](../Statements/Six.lean#L599) | [proof](../Results/Six.lean#L858) | `propext` |
| [`Six.node221`](../Statements/Six.lean#L601) | [proof](../Results/Six.lean#L861) | none |
| [`Six.node222`](../Statements/Six.lean#L603) | [proof](../Results/Six.lean#L864) | `propext` |
| [`Six.node223`](../Statements/Six.lean#L605) | [proof](../Results/Six.lean#L867) | `propext` |
| [`Six.node224`](../Statements/Six.lean#L607) | [proof](../Results/Six.lean#L870) | `propext` |
| [`Six.node225`](../Statements/Six.lean#L609) | [proof](../Results/Six.lean#L873) | `propext` |
| [`Six.node226`](../Statements/Six.lean#L611) | [proof](../Results/Six.lean#L876) | none |
| [`Six.node227`](../Statements/Six.lean#L613) | [proof](../Results/Six.lean#L879) | none |
| [`Six.node228`](../Statements/Six.lean#L615) | [proof](../Results/Six.lean#L882) | `propext` |
| [`Six.node229`](../Statements/Six.lean#L617) | [proof](../Results/Six.lean#L885) | none |
| [`Six.node230`](../Statements/Six.lean#L619) | [proof](../Results/Six.lean#L888) | none |
| [`Six.node231`](../Statements/Six.lean#L621) | [proof](../Results/Six.lean#L891) | `propext` |
| [`Six.node232`](../Statements/Six.lean#L623) | [proof](../Results/Six.lean#L894) | `propext` |
| [`Six.node233`](../Statements/Six.lean#L625) | [proof](../Results/Six.lean#L897) | none |
| [`Six.node234`](../Statements/Six.lean#L627) | [proof](../Results/Six.lean#L900) | `propext` |
| [`Six.node235`](../Statements/Six.lean#L629) | [proof](../Results/Six.lean#L903) | none |
| [`Six.node236`](../Statements/Six.lean#L631) | [proof](../Results/Six.lean#L906) | `propext` |
| [`Six.node237`](../Statements/Six.lean#L633) | [proof](../Results/Six.lean#L909) | `propext` |
| [`Six.node238`](../Statements/Six.lean#L635) | [proof](../Results/Six.lean#L912) | `propext` |
| [`Six.node239`](../Statements/Six.lean#L637) | [proof](../Results/Six.lean#L915) | none |
| [`Six.node240`](../Statements/Six.lean#L639) | [proof](../Results/Six.lean#L918) | `propext` |
| [`Six.node241`](../Statements/Six.lean#L641) | [proof](../Results/Six.lean#L921) | `propext` |
| [`Six.node242`](../Statements/Six.lean#L643) | [proof](../Results/Six.lean#L924) | `propext` |
| [`Six.node243`](../Statements/Six.lean#L645) | [proof](../Results/Six.lean#L927) | `propext` |
| [`Six.node244`](../Statements/Six.lean#L647) | [proof](../Results/Six.lean#L930) | `propext` |
| [`Six.node245`](../Statements/Six.lean#L649) | [proof](../Results/Six.lean#L933) | none |
| [`Six.node246`](../Statements/Six.lean#L651) | [proof](../Results/Six.lean#L936) | none |
| [`Six.node247`](../Statements/Six.lean#L653) | [proof](../Results/Six.lean#L939) | `propext` |
| [`Six.node248`](../Statements/Six.lean#L655) | [proof](../Results/Six.lean#L942) | none |
| [`Six.node249`](../Statements/Six.lean#L657) | [proof](../Results/Six.lean#L945) | none |
| [`Six.node250`](../Statements/Six.lean#L659) | [proof](../Results/Six.lean#L948) | `propext` |
| [`Six.node251`](../Statements/Six.lean#L661) | [proof](../Results/Six.lean#L951) | `propext` |
| [`Six.node252`](../Statements/Six.lean#L663) | [proof](../Results/Six.lean#L954) | none |
| [`Six.node253`](../Statements/Six.lean#L665) | [proof](../Results/Six.lean#L957) | none |
| [`Six.node254`](../Statements/Six.lean#L667) | [proof](../Results/Six.lean#L960) | `propext` |
| [`Six.node255`](../Statements/Six.lean#L669) | [proof](../Results/Six.lean#L963) | none |
| [`Six.node256`](../Statements/Six.lean#L671) | [proof](../Results/Six.lean#L966) | `propext` |
| [`Six.node257`](../Statements/Six.lean#L673) | [proof](../Results/Six.lean#L969) | `propext` |
| [`Six.node258`](../Statements/Six.lean#L675) | [proof](../Results/Six.lean#L972) | `propext` |
| [`Six.node259`](../Statements/Six.lean#L677) | [proof](../Results/Six.lean#L975) | none |
| [`Six.node260`](../Statements/Six.lean#L679) | [proof](../Results/Six.lean#L978) | none |
| [`Six.node261`](../Statements/Six.lean#L681) | [proof](../Results/Six.lean#L981) | `propext` |
| [`Six.node262`](../Statements/Six.lean#L683) | [proof](../Results/Six.lean#L984) | `propext` |
| [`Six.node263`](../Statements/Six.lean#L685) | [proof](../Results/Six.lean#L987) | none |
| [`Six.node264`](../Statements/Six.lean#L687) | [proof](../Results/Six.lean#L990) | `propext` |
| [`Six.node265`](../Statements/Six.lean#L689) | [proof](../Results/Six.lean#L993) | `propext` |
| [`Six.node266`](../Statements/Six.lean#L691) | [proof](../Results/Six.lean#L996) | `propext` |
| [`Six.node267`](../Statements/Six.lean#L693) | [proof](../Results/Six.lean#L999) | `propext` |
| [`Six.node268`](../Statements/Six.lean#L695) | [proof](../Results/Six.lean#L1002) | none |
| [`Six.node269`](../Statements/Six.lean#L697) | [proof](../Results/Six.lean#L1005) | `propext` |
| [`Six.node270`](../Statements/Six.lean#L699) | [proof](../Results/Six.lean#L1008) | `propext` |
| [`Six.node271`](../Statements/Six.lean#L701) | [proof](../Results/Six.lean#L1011) | `propext` |
| [`Six.node272`](../Statements/Six.lean#L703) | [proof](../Results/Six.lean#L1014) | `propext` |
| [`Six.node273`](../Statements/Six.lean#L705) | [proof](../Results/Six.lean#L1017) | `propext` |
| [`Six.node274`](../Statements/Six.lean#L707) | [proof](../Results/Six.lean#L1020) | `propext` |
| [`Six.adaptiveBound`](../Statements/Six.lean#L709) | [proof](../Results/Six.lean#L1023) | `propext` |
| [`Six.allPlans`](../Statements/Six.lean#L711) | [proof](../Results/Six.lean#L1028) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.covers`](../Statements/Six.lean#L728) | [proof](../Results/Six.lean#L1048) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.eleven`](../Statements/Six.lean#L731) | [proof](../Results/Six.lean#L1063) | none |
| [`Six.exhaustive`](../Statements/Six.lean#L733) | [proof](../Results/Six.lean#L1065) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.schedule`](../Statements/Six.lean#L739) | [proof](../Results/Six.lean#L1073) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.lottery`](../Statements/Six.lean#L746) | [proof](../Results/Six.lean#L1081) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.mixedSchedules`](../Statements/Six.lean#L750) | [proof](../Results/Six.lean#L1097) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Six.mixedPlans`](../Statements/Six.lean#L754) | [proof](../Results/Six.lean#L1105) | `Classical.choice`, `Quot.sound`, `propext` |

## Trace24

| Statement | Proof | Axioms |
|---|---|---|
| [`NewC24.covered`](../Statements/Trace24.lean#L135) | [proof](../Results/Trace24.lean#L135) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC24.allLowerIndices`](../Statements/Trace24.lean#L139) | [proof](../Results/Trace24.lean#L153) | none |
| [`NewC24.allLeafIntervals`](../Statements/Trace24.lean#L143) | [proof](../Results/Trace24.lean#L157) | none |
| [`NewC24.allUpperIndices`](../Statements/Trace24.lean#L146) | [proof](../Results/Trace24.lean#L160) | none |
| [`NewC24.allUpperBounds`](../Statements/Trace24.lean#L155) | [proof](../Results/Trace24.lean#L169) | none |
| [`NewC24.upperBoundAt`](../Statements/Trace24.lean#L157) | [proof](../Results/Trace24.lean#L171) | `Quot.sound`, `propext` |
| [`NewC24.allLowerCovers`](../Statements/Trace24.lean#L160) | [proof](../Results/Trace24.lean#L175) | `Classical.choice`, `Quot.sound`, `propext` |

## VolIA

| Statement | Proof | Axioms |
|---|---|---|
| [`NewA.curtailed`](../Statements/VolIA.lean#L5) | [proof](../Results/VolIA.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.outgoing`](../Statements/VolIA.lean#L8) | [proof](../Results/VolIA.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.prefixCriterion`](../Statements/VolIA.lean#L16) | [proof](../Results/VolIA.lean#L22) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.interval`](../Statements/VolIA.lean#L32) | [proof](../Results/VolIA.lean#L53) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.binaryEnds`](../Statements/VolIA.lean#L36) | [proof](../Results/VolIA.lean#L72) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.winner`](../Statements/VolIA.lean#L40) | [proof](../Results/VolIA.lean#L83) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.gradeSharp`](../Statements/VolIA.lean#L49) | [proof](../Results/VolIA.lean#L117) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.auditWidth`](../Statements/VolIA.lean#L54) | [proof](../Results/VolIA.lean#L137) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.protectedFallback`](../Statements/VolIA.lean#L58) | [proof](../Results/VolIA.lean#L143) | none |
| [`NewA.reversal`](../Statements/VolIA.lean#L82) | [proof](../Results/VolIA.lean#L167) | `Classical.choice`, `propext` |
| [`NewA.sumTail`](../Statements/VolIA.lean#L94) | [proof](../Results/VolIA.lean#L179) | `propext` |
| [`NewA.initialBlock`](../Statements/VolIA.lean#L96) | [proof](../Results/VolIA.lean#L184) | `propext` |
| [`NewA.fiveWitness`](../Statements/VolIA.lean#L101) | [proof](../Results/VolIA.lean#L197) | `Classical.choice`, `propext` |
| [`NewA.farkasRows`](../Statements/VolIA.lean#L108) | [proof](../Results/VolIA.lean#L204) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lensIncreasing`](../Statements/VolIA.lean#L118) | [proof](../Results/VolIA.lean#L227) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lensDecreasing`](../Statements/VolIA.lean#L122) | [proof](../Results/VolIA.lean#L243) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lensCorners`](../Statements/VolIA.lean#L126) | [proof](../Results/VolIA.lean#L251) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lensFlat`](../Statements/VolIA.lean#L129) | [proof](../Results/VolIA.lean#L254) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lensMidpoint`](../Statements/VolIA.lean#L133) | [proof](../Results/VolIA.lean#L272) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.sectorLower`](../Statements/VolIA.lean#L144) | [proof](../Results/VolIA.lean#L287) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.sectorUpper`](../Statements/VolIA.lean#L148) | [proof](../Results/VolIA.lean#L307) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.sectorCap`](../Statements/VolIA.lean#L152) | [proof](../Results/VolIA.lean#L326) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.enlarged`](../Statements/VolIA.lean#L159) | [proof](../Results/VolIA.lean#L336) | `Quot.sound`, `propext` |
| [`NewA.enlargeSize`](../Statements/VolIA.lean#L162) | [proof](../Results/VolIA.lean#L341) | `Quot.sound`, `propext` |
| [`NewA.supportGrowth`](../Statements/VolIA.lean#L173) | [proof](../Results/VolIA.lean#L366) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.locality`](../Statements/VolIA.lean#L177) | [proof](../Results/VolIA.lean#L378) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.deviation`](../Statements/VolIA.lean#L182) | [proof](../Results/VolIA.lean#L388) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.certificate`](../Statements/VolIA.lean#L185) | [proof](../Results/VolIA.lean#L398) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.scanBudget`](../Statements/VolIA.lean#L199) | [proof](../Results/VolIA.lean#L441) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.scanCap`](../Statements/VolIA.lean#L204) | [proof](../Results/VolIA.lean#L469) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.adaptiveCount`](../Statements/VolIA.lean#L207) | [proof](../Results/VolIA.lean#L489) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.extraProbe`](../Statements/VolIA.lean#L210) | [proof](../Results/VolIA.lean#L496) | none |
| [`NewA.localCross`](../Statements/VolIA.lean#L226) | [proof](../Results/VolIA.lean#L512) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.rankCross`](../Statements/VolIA.lean#L230) | [proof](../Results/VolIA.lean#L518) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.rankMatches`](../Statements/VolIA.lean#L237) | [proof](../Results/VolIA.lean#L542) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lostFormula`](../Statements/VolIA.lean#L246) | [proof](../Results/VolIA.lean#L558) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.dyadicFloorSum`](../Statements/VolIA.lean#L262) | [proof](../Results/VolIA.lean#L584) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.shiftFloor`](../Statements/VolIA.lean#L265) | [proof](../Results/VolIA.lean#L600) | `propext` |
| [`NewA.binarySum`](../Statements/VolIA.lean#L268) | [proof](../Results/VolIA.lean#L608) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.lostColumns`](../Statements/VolIA.lean#L271) | [proof](../Results/VolIA.lean#L618) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.summationByParts`](../Statements/VolIA.lean#L282) | [proof](../Results/VolIA.lean#L632) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.positiveTotal`](../Statements/VolIA.lean#L285) | [proof](../Results/VolIA.lean#L643) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.strictPrefix`](../Statements/VolIA.lean#L288) | [proof](../Results/VolIA.lean#L657) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.spectralComparison`](../Statements/VolIA.lean#L293) | [proof](../Results/VolIA.lean#L677) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.recoverRectangle`](../Statements/VolIA.lean#L299) | [proof](../Results/VolIA.lean#L691) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.flipRank`](../Statements/VolIA.lean#L308) | [proof](../Results/VolIA.lean#L707) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.aucUpper`](../Statements/VolIA.lean#L316) | [proof](../Results/VolIA.lean#L717) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.aucBounds`](../Statements/VolIA.lean#L320) | [proof](../Results/VolIA.lean#L730) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.aucTight`](../Statements/VolIA.lean#L326) | [proof](../Results/VolIA.lean#L741) | `propext` |
| [`NewA.leaves30_40`](../Statements/VolIA.lean#L364) | [proof](../Results/VolIA.lean#L784) | none |
| [`NewA.leaves40_40`](../Statements/VolIA.lean#L377) | [proof](../Results/VolIA.lean#L797) | none |
| [`NewA.leaves40_54`](../Statements/VolIA.lean#L398) | [proof](../Results/VolIA.lean#L818) | none |
| [`NewA.cutTranslation`](../Statements/VolIA.lean#L406) | [proof](../Results/VolIA.lean#L826) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewA.offsetTotal`](../Statements/VolIA.lean#L410) | [proof](../Results/VolIA.lean#L833) | `propext` |
| [`NewA.strictCost`](../Statements/VolIA.lean#L425) | [proof](../Results/VolIA.lean#L851) | `Classical.choice`, `Quot.sound`, `propext` |

## VolIB

| Statement | Proof | Axioms |
|---|---|---|
| [`NewB.coverSubset`](../Statements/VolIB.lean#L5) | [proof](../Results/VolIB.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.packingBound`](../Statements/VolIB.lean#L8) | [proof](../Results/VolIB.lean#L21) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.powerDifference`](../Statements/VolIB.lean#L14) | [proof](../Results/VolIB.lean#L37) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.listFidelity`](../Statements/VolIB.lean#L17) | [proof](../Results/VolIB.lean#L49) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.effectiveBoard`](../Statements/VolIB.lean#L34) | [proof](../Results/VolIB.lean#L73) | `Quot.sound` |
| [`NewB.replayIdentity`](../Statements/VolIB.lean#L38) | [proof](../Results/VolIB.lean#L87) | `Quot.sound` |
| [`NewB.firstDifference`](../Statements/VolIB.lean#L46) | [proof](../Results/VolIB.lean#L104) | `propext` |
| [`NewB.oblivious`](../Statements/VolIB.lean#L55) | [proof](../Results/VolIB.lean#L123) | none |
| [`NewB.binaryRange`](../Statements/VolIB.lean#L67) | [proof](../Results/VolIB.lean#L140) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.binaryEndpoints`](../Statements/VolIB.lean#L72) | [proof](../Results/VolIB.lean#L155) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.splitIntervals`](../Statements/VolIB.lean#L79) | [proof](../Results/VolIB.lean#L171) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.nonemptyRanges`](../Statements/VolIB.lean#L99) | [proof](../Results/VolIB.lean#L197) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.priorRange`](../Statements/VolIB.lean#L102) | [proof](../Results/VolIB.lean#L210) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.goldTotal`](../Statements/VolIB.lean#L105) | [proof](../Results/VolIB.lean#L232) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.lowerSupport`](../Statements/VolIB.lean#L112) | [proof](../Results/VolIB.lean#L244) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.upperSupport`](../Statements/VolIB.lean#L114) | [proof](../Results/VolIB.lean#L258) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.sumSupport`](../Statements/VolIB.lean#L116) | [proof](../Results/VolIB.lean#L274) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.globalSupport`](../Statements/VolIB.lean#L119) | [proof](../Results/VolIB.lean#L287) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.interval`](../Statements/VolIB.lean#L122) | [proof](../Results/VolIB.lean#L303) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.validBetween`](../Statements/VolIB.lean#L125) | [proof](../Results/VolIB.lean#L315) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.priorInterval`](../Statements/VolIB.lean#L129) | [proof](../Results/VolIB.lean#L328) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.thermalFactor`](../Statements/VolIB.lean#L134) | [proof](../Results/VolIB.lean#L340) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.thermalSum`](../Statements/VolIB.lean#L142) | [proof](../Results/VolIB.lean#L360) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tilted`](../Statements/VolIB.lean#L150) | [proof](../Results/VolIB.lean#L374) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.repairFormula`](../Statements/VolIB.lean#L158) | [proof](../Results/VolIB.lean#L388) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.exactPower`](../Statements/VolIB.lean#L161) | [proof](../Results/VolIB.lean#L397) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.repairPositive`](../Statements/VolIB.lean#L165) | [proof](../Results/VolIB.lean#L412) | `Quot.sound`, `propext` |
| [`NewB.dotCongr`](../Statements/VolIB.lean#L175) | [proof](../Results/VolIB.lean#L425) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.dotZero`](../Statements/VolIB.lean#L178) | [proof](../Results/VolIB.lean#L431) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.crossDot`](../Statements/VolIB.lean#L181) | [proof](../Results/VolIB.lean#L438) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.missingDirection`](../Statements/VolIB.lean#L184) | [proof](../Results/VolIB.lean#L447) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.sqPositive`](../Statements/VolIB.lean#L187) | [proof](../Results/VolIB.lean#L491) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.normPositive`](../Statements/VolIB.lean#L189) | [proof](../Results/VolIB.lean#L499) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.gramObstruction`](../Statements/VolIB.lean#L195) | [proof](../Results/VolIB.lean#L515) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.zeroBranch`](../Statements/VolIB.lean#L211) | [proof](../Results/VolIB.lean#L542) | none |
| [`NewB.adaptiveError`](../Statements/VolIB.lean#L217) | [proof](../Results/VolIB.lean#L553) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.hermiteStep`](../Statements/VolIB.lean#L224) | [proof](../Results/VolIB.lean#L568) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.hermiteSquare`](../Statements/VolIB.lean#L228) | [proof](../Results/VolIB.lean#L574) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.propagatedBound`](../Statements/VolIB.lean#L232) | [proof](../Results/VolIB.lean#L584) | `propext` |
| [`NewB.hermiteRatio`](../Statements/VolIB.lean#L245) | [proof](../Results/VolIB.lean#L608) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmLength`](../Statements/VolIB.lean#L253) | [proof](../Results/VolIB.lean#L626) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmAppend`](../Statements/VolIB.lean#L259) | [proof](../Results/VolIB.lean#L635) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmFlip`](../Statements/VolIB.lean#L262) | [proof](../Results/VolIB.lean#L643) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmDifference`](../Statements/VolIB.lean#L269) | [proof](../Results/VolIB.lean#L653) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmMoments`](../Statements/VolIB.lean#L272) | [proof](../Results/VolIB.lean#L660) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.lagJoin`](../Statements/VolIB.lean#L284) | [proof](../Results/VolIB.lean#L681) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.lagFlip`](../Statements/VolIB.lean#L288) | [proof](../Results/VolIB.lean#L698) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmEnds`](../Statements/VolIB.lean#L290) | [proof](../Results/VolIB.lean#L709) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.tmLag`](../Statements/VolIB.lean#L293) | [proof](../Results/VolIB.lean#L728) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.leafLaw`](../Statements/VolIB.lean#L313) | [proof](../Results/VolIB.lean#L762) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.chordIdentity`](../Statements/VolIB.lean#L318) | [proof](../Results/VolIB.lean#L775) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.extreme`](../Statements/VolIB.lean#L321) | [proof](../Results/VolIB.lean#L782) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.chord`](../Statements/VolIB.lean#L324) | [proof](../Results/VolIB.lean#L789) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.strictChord`](../Statements/VolIB.lean#L327) | [proof](../Results/VolIB.lean#L805) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.fallingFac`](../Statements/VolIB.lean#L342) | [proof](../Results/VolIB.lean#L833) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.risingFac`](../Statements/VolIB.lean#L345) | [proof](../Results/VolIB.lean#L844) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.eigenFac`](../Statements/VolIB.lean#L349) | [proof](../Results/VolIB.lean#L853) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.eigenPositive`](../Statements/VolIB.lean#L352) | [proof](../Results/VolIB.lean#L861) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.eigenRatio`](../Statements/VolIB.lean#L354) | [proof](../Results/VolIB.lean#L870) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.eigenDecreases`](../Statements/VolIB.lean#L357) | [proof](../Results/VolIB.lean#L878) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.eigenTail`](../Statements/VolIB.lean#L364) | [proof](../Results/VolIB.lean#L887) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.walkDelta`](../Statements/VolIB.lean#L373) | [proof](../Results/VolIB.lean#L902) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.steinStep`](../Statements/VolIB.lean#L376) | [proof](../Results/VolIB.lean#L910) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewB.stein`](../Statements/VolIB.lean#L380) | [proof](../Results/VolIB.lean#L918) | `Classical.choice`, `Quot.sound`, `propext` |

## VolIC

| Statement | Proof | Axioms |
|---|---|---|
| [`NewC.adjacent`](../Statements/VolIC.lean#L14) | [proof](../Results/VolIC.lean#L14) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.memoryTail`](../Statements/VolIC.lean#L17) | [proof](../Results/VolIC.lean#L34) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.intensityRow`](../Statements/VolIC.lean#L27) | [proof](../Results/VolIC.lean#L51) | `Classical.choice`, `propext` |
| [`NewC.intensityFrob`](../Statements/VolIC.lean#L32) | [proof](../Results/VolIC.lean#L63) | `Classical.choice`, `propext` |
| [`NewC.intensityEqualNorm`](../Statements/VolIC.lean#L37) | [proof](../Results/VolIC.lean#L76) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.valuePlus`](../Statements/VolIC.lean#L57) | [proof](../Results/VolIC.lean#L98) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.valueScale`](../Statements/VolIC.lean#L59) | [proof](../Results/VolIC.lean#L106) | `propext` |
| [`NewC.valueTimes`](../Statements/VolIC.lean#L62) | [proof](../Results/VolIC.lean#L113) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.valueRising`](../Statements/VolIC.lean#L72) | [proof](../Results/VolIC.lean#L127) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.blockChecks`](../Statements/VolIC.lean#L96) | [proof](../Results/VolIC.lean#L154) | none |
| [`NewC.blockRatio`](../Statements/VolIC.lean#L100) | [proof](../Results/VolIC.lean#L158) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.monotoneBlock`](../Statements/VolIC.lean#L105) | [proof](../Results/VolIC.lean#L166) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.doublingEndpoints`](../Statements/VolIC.lean#L109) | [proof](../Results/VolIC.lean#L182) | none |
| [`NewC.chordFactor`](../Statements/VolIC.lean#L116) | [proof](../Results/VolIC.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.chordBound`](../Statements/VolIC.lean#L120) | [proof](../Results/VolIC.lean#L201) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.thresholdRound`](../Statements/VolIC.lean#L123) | [proof](../Results/VolIC.lean#L210) | none |
| [`NewC.nonnegativeSquare`](../Statements/VolIC.lean#L128) | [proof](../Results/VolIC.lean#L215) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.oneTriangle`](../Statements/VolIC.lean#L130) | [proof](../Results/VolIC.lean#L221) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.allTriangles`](../Statements/VolIC.lean#L133) | [proof](../Results/VolIC.lean#L230) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.trianglesTight`](../Statements/VolIC.lean#L137) | [proof](../Results/VolIC.lean#L238) | none |
| [`NewC.scoreConstant`](../Statements/VolIC.lean#L140) | [proof](../Results/VolIC.lean#L241) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.effectBounds`](../Statements/VolIC.lean#L145) | [proof](../Results/VolIC.lean#L246) | none |
| [`NewC.switchRoots`](../Statements/VolIC.lean#L156) | [proof](../Results/VolIC.lean#L257) | none |
| [`NewC.switchSigns`](../Statements/VolIC.lean#L167) | [proof](../Results/VolIC.lean#L268) | none |
| [`NewC.cubicStrict`](../Statements/VolIC.lean#L171) | [proof](../Results/VolIC.lean#L274) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.qOneEliminated`](../Statements/VolIC.lean#L174) | [proof](../Results/VolIC.lean#L283) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.sixWitness`](../Statements/VolIC.lean#L177) | [proof](../Results/VolIC.lean#L286) | none |
| [`NewC.greedyAttains`](../Statements/VolIC.lean#L197) | [proof](../Results/VolIC.lean#L306) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.greedyComparison`](../Statements/VolIC.lean#L200) | [proof](../Results/VolIC.lean#L316) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.greedyMaximum`](../Statements/VolIC.lean#L203) | [proof](../Results/VolIC.lean#L330) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.firstSwitch`](../Statements/VolIC.lean#L207) | [proof](../Results/VolIC.lean#L335) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.clippedMonotone`](../Statements/VolIC.lean#L217) | [proof](../Results/VolIC.lean#L345) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.levelStrict`](../Statements/VolIC.lean#L220) | [proof](../Results/VolIC.lean#L351) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.levelBracket`](../Statements/VolIC.lean#L223) | [proof](../Results/VolIC.lean#L356) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.interpolateMin`](../Statements/VolIC.lean#L226) | [proof](../Results/VolIC.lean#L372) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.interpolateClipped`](../Statements/VolIC.lean#L229) | [proof](../Results/VolIC.lean#L384) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.interpolateLevel`](../Statements/VolIC.lean#L233) | [proof](../Results/VolIC.lean#L393) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.waterLevel`](../Statements/VolIC.lean#L237) | [proof](../Results/VolIC.lean#L403) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.sameCurve`](../Statements/VolIC.lean#L243) | [proof](../Results/VolIC.lean#L438) | `Classical.choice`, `propext` |
| [`NewC.sharedPrediction`](../Statements/VolIC.lean#L251) | [proof](../Results/VolIC.lean#L459) | `Classical.choice`, `propext` |
| [`NewC.balancedPrediction`](../Statements/VolIC.lean#L254) | [proof](../Results/VolIC.lean#L467) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.hMonotone`](../Statements/VolIC.lean#L262) | [proof](../Results/VolIC.lean#L488) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.rankStep`](../Statements/VolIC.lean#L267) | [proof](../Results/VolIC.lean#L496) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.rankOne`](../Statements/VolIC.lean#L272) | [proof](../Results/VolIC.lean#L515) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.separatedSquare`](../Statements/VolIC.lean#L277) | [proof](../Results/VolIC.lean#L523) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.strictWinner`](../Statements/VolIC.lean#L283) | [proof](../Results/VolIC.lean#L545) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.totalWeighted`](../Statements/VolIC.lean#L287) | [proof](../Results/VolIC.lean#L580) | `propext` |
| [`NewC.totalMonotone`](../Statements/VolIC.lean#L290) | [proof](../Results/VolIC.lean#L588) | `propext` |
| [`NewC.pairCS`](../Statements/VolIC.lean#L293) | [proof](../Results/VolIC.lean#L596) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.finiteCS`](../Statements/VolIC.lean#L295) | [proof](../Results/VolIC.lean#L604) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.extremaPower`](../Statements/VolIC.lean#L299) | [proof](../Results/VolIC.lean#L615) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.amplitudeIntensity`](../Statements/VolIC.lean#L303) | [proof](../Results/VolIC.lean#L629) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.tailEnergy`](../Statements/VolIC.lean#L306) | [proof](../Results/VolIC.lean#L638) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.clippedBounds`](../Statements/VolIC.lean#L311) | [proof](../Results/VolIC.lean#L648) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.levelBounds`](../Statements/VolIC.lean#L314) | [proof](../Results/VolIC.lean#L656) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewC.rankOneFormula`](../Statements/VolIC.lean#L317) | [proof](../Results/VolIC.lean#L663) | `Classical.choice`, `Quot.sound`, `propext` |

## VolIID

| Statement | Proof | Axioms |
|---|---|---|
| [`NewD.agreeShift`](../Statements/VolIID.lean#L10) | [proof](../Results/VolIID.lean#L10) | `Quot.sound`, `propext` |
| [`NewD.commonConverter`](../Statements/VolIID.lean#L14) | [proof](../Results/VolIID.lean#L23) | `Quot.sound`, `propext` |
| [`NewD.repeatedMass`](../Statements/VolIID.lean#L21) | [proof](../Results/VolIID.lean#L45) | `propext` |
| [`NewD.repeatedRegret`](../Statements/VolIID.lean#L24) | [proof](../Results/VolIID.lean#L49) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.pairMonotone`](../Statements/VolIID.lean#L35) | [proof](../Results/VolIID.lean#L66) | none |
| [`NewD.reviewerOptima`](../Statements/VolIID.lean#L45) | [proof](../Results/VolIID.lean#L81) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.strongReversal`](../Statements/VolIID.lean#L55) | [proof](../Results/VolIID.lean#L122) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.branch`](../Statements/VolIID.lean#L67) | [proof](../Results/VolIID.lean#L152) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.sameTwo`](../Statements/VolIID.lean#L70) | [proof](../Results/VolIID.lean#L156) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.rangeThree`](../Statements/VolIID.lean#L74) | [proof](../Results/VolIID.lean#L162) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.fourBound`](../Statements/VolIID.lean#L79) | [proof](../Results/VolIID.lean#L168) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.fiveFourths`](../Statements/VolIID.lean#L88) | [proof](../Results/VolIID.lean#L179) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.optimalRow`](../Statements/VolIID.lean#L108) | [proof](../Results/VolIID.lean#L204) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.optimalPolicy`](../Statements/VolIID.lean#L112) | [proof](../Results/VolIID.lean#L219) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.swapCoins`](../Statements/VolIID.lean#L116) | [proof](../Results/VolIID.lean#L229) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.fixedChoices`](../Statements/VolIID.lean#L119) | [proof](../Results/VolIID.lean#L234) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.gridWitness`](../Statements/VolIID.lean#L133) | [proof](../Results/VolIID.lean#L252) | `Classical.choice`, `propext` |
| [`NewD.leafExpansion`](../Statements/VolIID.lean#L159) | [proof](../Results/VolIID.lean#L278) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.splitIntegral`](../Statements/VolIID.lean#L164) | [proof](../Results/VolIID.lean#L287) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.flipIntegral`](../Statements/VolIID.lean#L167) | [proof](../Results/VolIID.lean#L295) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.momentFormula`](../Statements/VolIID.lean#L170) | [proof](../Results/VolIID.lean#L305) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.pureLeaf`](../Statements/VolIID.lean#L174) | [proof](../Results/VolIID.lean#L314) | none |
| [`NewD.chartReplay`](../Statements/VolIID.lean#L200) | [proof](../Results/VolIID.lean#L341) | none |
| [`NewD.penalty`](../Statements/VolIID.lean#L210) | [proof](../Results/VolIID.lean#L351) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.repairing`](../Statements/VolIID.lean#L216) | [proof](../Results/VolIID.lean#L357) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.pairSlack`](../Statements/VolIID.lean#L219) | [proof](../Results/VolIID.lean#L360) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.allFull`](../Statements/VolIID.lean#L224) | [proof](../Results/VolIID.lean#L365) | `propext` |
| [`NewD.weights`](../Statements/VolIID.lean#L231) | [proof](../Results/VolIID.lean#L375) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.clipped`](../Statements/VolIID.lean#L236) | [proof](../Results/VolIID.lean#L380) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.stableRow`](../Statements/VolIID.lean#L240) | [proof](../Results/VolIID.lean#L386) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.stableFromClipping`](../Statements/VolIID.lean#L247) | [proof](../Results/VolIID.lean#L395) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.candidateOrder`](../Statements/VolIID.lean#L256) | [proof](../Results/VolIID.lean#L414) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.rayEquation`](../Statements/VolIID.lean#L264) | [proof](../Results/VolIID.lean#L434) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.uniqueRay`](../Statements/VolIID.lean#L267) | [proof](../Results/VolIID.lean#L451) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.nonnegativeSquare`](../Statements/VolIID.lean#L272) | [proof](../Results/VolIID.lean#L463) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.diskGap`](../Statements/VolIID.lean#L274) | [proof](../Results/VolIID.lean#L469) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.disk`](../Statements/VolIID.lean#L278) | [proof](../Results/VolIID.lean#L482) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.diskAttained`](../Statements/VolIID.lean#L283) | [proof](../Results/VolIID.lean#L493) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.cauchy`](../Statements/VolIID.lean#L287) | [proof](../Results/VolIID.lean#L503) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.factSucc`](../Statements/VolIID.lean#L299) | [proof](../Results/VolIID.lean#L521) | none |
| [`NewD.factPos`](../Statements/VolIID.lean#L301) | [proof](../Results/VolIID.lean#L523) | none |
| [`NewD.combFact`](../Statements/VolIID.lean#L303) | [proof](../Results/VolIID.lean#L528) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.stopRatio`](../Statements/VolIID.lean#L306) | [proof](../Results/VolIID.lean#L548) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.seriesShift`](../Statements/VolIID.lean#L317) | [proof](../Results/VolIID.lean#L567) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.pairExpansion`](../Statements/VolIID.lean#L325) | [proof](../Results/VolIID.lean#L582) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.symmetricPerm`](../Statements/VolIID.lean#L331) | [proof](../Results/VolIID.lean#L590) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.oneSide`](../Statements/VolIID.lean#L334) | [proof](../Results/VolIID.lean#L608) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.transfer`](../Statements/VolIID.lean#L340) | [proof](../Results/VolIID.lean#L625) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.equalMassMaximum`](../Statements/VolIID.lean#L344) | [proof](../Results/VolIID.lean#L639) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.fallStep`](../Statements/VolIID.lean#L352) | [proof](../Results/VolIID.lean#L682) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.collisionFormula`](../Statements/VolIID.lean#L354) | [proof](../Results/VolIID.lean#L697) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.collisionMaximum`](../Statements/VolIID.lean#L357) | [proof](../Results/VolIID.lean#L716) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.elevenExample`](../Statements/VolIID.lean#L360) | [proof](../Results/VolIID.lean#L721) | none |
| [`NewD.availability`](../Statements/VolIID.lean#L365) | [proof](../Results/VolIID.lean#L726) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.uniqueRecovery`](../Statements/VolIID.lean#L371) | [proof](../Results/VolIID.lean#L763) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.visibility`](../Statements/VolIID.lean#L377) | [proof](../Results/VolIID.lean#L773) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.signFloor`](../Statements/VolIID.lean#L383) | [proof](../Results/VolIID.lean#L794) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewD.twoAvailabilities`](../Statements/VolIID.lean#L386) | [proof](../Results/VolIID.lean#L799) | `Classical.choice`, `propext` |

## VolIIE

| Statement | Proof | Axioms |
|---|---|---|
| [`NewE.noOddWalk`](../Statements/VolIIE.lean#L12) | [proof](../Results/VolIIE.lean#L12) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.nonzeroWalk`](../Statements/VolIIE.lean#L21) | [proof](../Results/VolIIE.lean#L48) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.traceCancellation`](../Statements/VolIIE.lean#L25) | [proof](../Results/VolIIE.lean#L61) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.isumAdd`](../Statements/VolIIE.lean#L34) | [proof](../Results/VolIIE.lean#L79) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.isumMul`](../Statements/VolIIE.lean#L37) | [proof](../Results/VolIIE.lean#L87) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.offFormula`](../Statements/VolIIE.lean#L43) | [proof](../Results/VolIIE.lean#L98) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.pairings`](../Statements/VolIIE.lean#L46) | [proof](../Results/VolIIE.lean#L112) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.varianceBound`](../Statements/VolIIE.lean#L51) | [proof](../Results/VolIIE.lean#L121) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.totAdd`](../Statements/VolIIE.lean#L59) | [proof](../Results/VolIIE.lean#L134) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.totScale`](../Statements/VolIIE.lean#L62) | [proof](../Results/VolIIE.lean#L142) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.totNat`](../Statements/VolIIE.lean#L65) | [proof](../Results/VolIIE.lean#L150) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.square`](../Statements/VolIIE.lean#L68) | [proof](../Results/VolIIE.lean#L161) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.scoreExpansion`](../Statements/VolIIE.lean#L90) | [proof](../Results/VolIIE.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.zeroLoss`](../Statements/VolIIE.lean#L93) | [proof](../Results/VolIIE.lean#L196) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.siteRigidity`](../Statements/VolIIE.lean#L96) | [proof](../Results/VolIIE.lean#L204) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.totSub`](../Statements/VolIIE.lean#L104) | [proof](../Results/VolIIE.lean#L219) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.totConst`](../Statements/VolIIE.lean#L107) | [proof](../Results/VolIIE.lean#L227) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.shortForced`](../Statements/VolIIE.lean#L110) | [proof](../Results/VolIIE.lean#L236) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.wordPoint`](../Statements/VolIIE.lean#L119) | [proof](../Results/VolIIE.lean#L256) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.wordMean`](../Statements/VolIIE.lean#L122) | [proof](../Results/VolIIE.lean#L263) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.pathPoint`](../Statements/VolIIE.lean#L134) | [proof](../Results/VolIIE.lean#L280) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.totEq`](../Statements/VolIIE.lean#L137) | [proof](../Results/VolIIE.lean#L288) | `Quot.sound`, `propext` |
| [`NewE.matchingPath`](../Statements/VolIIE.lean#L140) | [proof](../Results/VolIIE.lean#L293) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.oneSwitch`](../Statements/VolIIE.lean#L146) | [proof](../Results/VolIIE.lean#L319) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.repeatId`](../Statements/VolIIE.lean#L158) | [proof](../Results/VolIIE.lean#L334) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.noiseId`](../Statements/VolIIE.lean#L162) | [proof](../Results/VolIIE.lean#L340) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.feedback`](../Statements/VolIIE.lean#L165) | [proof](../Results/VolIIE.lean#L347) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.debias`](../Statements/VolIIE.lean#L173) | [proof](../Results/VolIIE.lean#L369) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.safeCorrection`](../Statements/VolIIE.lean#L180) | [proof](../Results/VolIIE.lean#L389) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.shiftGaps`](../Statements/VolIIE.lean#L199) | [proof](../Results/VolIIE.lean#L415) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.shiftVand`](../Statements/VolIIE.lean#L202) | [proof](../Results/VolIIE.lean#L425) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.factorialProduct`](../Statements/VolIIE.lean#L209) | [proof](../Results/VolIIE.lean#L438) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.shiftFactorial`](../Statements/VolIIE.lean#L213) | [proof](../Results/VolIIE.lean#L447) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.hookRatio`](../Statements/VolIIE.lean#L216) | [proof](../Results/VolIIE.lean#L455) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.binomUpper`](../Statements/VolIIE.lean#L221) | [proof](../Results/VolIIE.lean#L462) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.lowExclude`](../Statements/VolIIE.lean#L224) | [proof](../Results/VolIIE.lean#L467) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.improvedUpper`](../Statements/VolIIE.lean#L228) | [proof](../Results/VolIIE.lean#L484) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.edgeMass`](../Statements/VolIIE.lean#L231) | [proof](../Results/VolIIE.lean#L502) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.bitExists`](../Statements/VolIIE.lean#L237) | [proof](../Results/VolIIE.lean#L523) | `propext` |
| [`NewE.bitUnique`](../Statements/VolIIE.lean#L239) | [proof](../Results/VolIIE.lean#L533) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.symmetricBits`](../Statements/VolIIE.lean#L241) | [proof](../Results/VolIIE.lean#L540) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.cancelTerms`](../Statements/VolIIE.lean#L246) | [proof](../Results/VolIIE.lean#L567) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.thirdConstraint`](../Statements/VolIIE.lean#L251) | [proof](../Results/VolIIE.lean#L587) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.noTransversal`](../Statements/VolIIE.lean#L256) | [proof](../Results/VolIIE.lean#L606) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.balancePlus`](../Statements/VolIIE.lean#L265) | [proof](../Results/VolIIE.lean#L627) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.balanceMinus`](../Statements/VolIIE.lean#L269) | [proof](../Results/VolIIE.lean#L633) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.balanceScale`](../Statements/VolIIE.lean#L273) | [proof](../Results/VolIIE.lean#L639) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.prefixClosed`](../Statements/VolIIE.lean#L283) | [proof](../Results/VolIIE.lean#L651) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.oneClosed`](../Statements/VolIIE.lean#L289) | [proof](../Results/VolIIE.lean#L679) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.secondBlock`](../Statements/VolIIE.lean#L295) | [proof](../Results/VolIIE.lean#L687) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.recoverMeans`](../Statements/VolIIE.lean#L300) | [proof](../Results/VolIIE.lean#L703) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.recoverPair`](../Statements/VolIIE.lean#L304) | [proof](../Results/VolIIE.lean#L730) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.allPathsIff`](../Statements/VolIIE.lean#L309) | [proof](../Results/VolIIE.lean#L765) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.matchingIff`](../Statements/VolIIE.lean#L318) | [proof](../Results/VolIIE.lean#L783) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewE.lotteryIff`](../Statements/VolIIE.lean#L328) | [proof](../Results/VolIIE.lean#L801) | `Classical.choice`, `Quot.sound`, `propext` |

## VolIIF

| Statement | Proof | Axioms |
|---|---|---|
| [`NewF.abel`](../Statements/VolIIF.lean#L9) | [proof](../Results/VolIIF.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.massLower`](../Statements/VolIIF.lean#L13) | [proof](../Results/VolIIF.lean#L18) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.sectorOrder`](../Statements/VolIIF.lean#L17) | [proof](../Results/VolIIF.lean#L33) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.sectorCut`](../Statements/VolIIF.lean#L25) | [proof](../Results/VolIIF.lean#L69) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.tangent21`](../Statements/VolIIF.lean#L30) | [proof](../Results/VolIIF.lean#L79) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.adj22`](../Statements/VolIIF.lean#L37) | [proof](../Results/VolIIF.lean#L92) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.peak22`](../Statements/VolIIF.lean#L43) | [proof](../Results/VolIIF.lean#L107) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.split22`](../Statements/VolIIF.lean#L48) | [proof](../Results/VolIIF.lean#L136) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.sqNonneg`](../Statements/VolIIF.lean#L56) | [proof](../Results/VolIIF.lean#L152) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.square23`](../Statements/VolIIF.lean#L58) | [proof](../Results/VolIIF.lean#L157) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.optimum23`](../Statements/VolIIF.lean#L62) | [proof](../Results/VolIIF.lean#L163) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.attain23`](../Statements/VolIIF.lean#L66) | [proof](../Results/VolIIF.lean#L176) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.lagrange`](../Statements/VolIIF.lean#L107) | [proof](../Results/VolIIF.lean#L226) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.cs`](../Statements/VolIIF.lean#L110) | [proof](../Results/VolIIF.lean#L231) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.monotone`](../Statements/VolIIF.lean#L113) | [proof](../Results/VolIIF.lean#L244) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.exchange`](../Statements/VolIIF.lean#L116) | [proof](../Results/VolIIF.lean#L249) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.contraction`](../Statements/VolIIF.lean#L125) | [proof](../Results/VolIIF.lean#L269) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.path24`](../Statements/VolIIF.lean#L135) | [proof](../Results/VolIIF.lean#L293) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.cycle24`](../Statements/VolIIF.lean#L141) | [proof](../Results/VolIIF.lean#L306) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.grouped25`](../Statements/VolIIF.lean#L144) | [proof](../Results/VolIIF.lean#L316) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.minority25`](../Statements/VolIIF.lean#L148) | [proof](../Results/VolIIF.lean#L326) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.factPos`](../Statements/VolIIF.lean#L163) | [proof](../Results/VolIIF.lean#L357) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.above`](../Statements/VolIIF.lean#L165) | [proof](../Results/VolIIF.lean#L362) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.diag`](../Statements/VolIIF.lean#L167) | [proof](../Results/VolIIF.lean#L372) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.factChoose`](../Statements/VolIIF.lean#L169) | [proof](../Results/VolIIF.lean#L377) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.nested`](../Statements/VolIIF.lean#L172) | [proof](../Results/VolIIF.lean#L399) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.alternating`](../Statements/VolIIF.lean#L180) | [proof](../Results/VolIIF.lean#L422) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.gapWeights`](../Statements/VolIIF.lean#L183) | [proof](../Results/VolIIF.lean#L432) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.fullRings`](../Statements/VolIIF.lean#L191) | [proof](../Results/VolIIF.lean#L449) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.finalRing`](../Statements/VolIIF.lean#L193) | [proof](../Results/VolIIF.lean#L454) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.cutoff`](../Statements/VolIIF.lean#L199) | [proof](../Results/VolIIF.lean#L463) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.rank27`](../Statements/VolIIF.lean#L202) | [proof](../Results/VolIIF.lean#L476) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.pearsonPoint`](../Statements/VolIIF.lean#L207) | [proof](../Results/VolIIF.lean#L483) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.pearson28`](../Statements/VolIIF.lean#L213) | [proof](../Results/VolIIF.lean#L513) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.pair29`](../Statements/VolIIF.lean#L243) | [proof](../Results/VolIIF.lean#L552) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.stepNorm`](../Statements/VolIIF.lean#L245) | [proof](../Results/VolIIF.lean#L557) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.wordNorm`](../Statements/VolIIF.lean#L247) | [proof](../Results/VolIIF.lean#L573) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.oddNonsquare`](../Statements/VolIIF.lean#L249) | [proof](../Results/VolIIF.lean#L578) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.divSq`](../Statements/VolIIF.lean#L251) | [proof](../Results/VolIIF.lean#L592) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.oddRelation`](../Statements/VolIIF.lean#L256) | [proof](../Results/VolIIF.lean#L607) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.sameSign`](../Statements/VolIIF.lean#L259) | [proof](../Results/VolIIF.lean#L625) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.starZero`](../Statements/VolIIF.lean#L267) | [proof](../Results/VolIIF.lean#L642) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.starLeft`](../Statements/VolIIF.lean#L269) | [proof](../Results/VolIIF.lean#L643) | `propext` |
| [`NewF.pascal`](../Statements/VolIIF.lean#L271) | [proof](../Results/VolIIF.lean#L645) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.hockey`](../Statements/VolIIF.lean#L274) | [proof](../Results/VolIIF.lean#L651) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.sumShift`](../Statements/VolIIF.lean#L276) | [proof](../Results/VolIIF.lean#L656) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.sumAdd`](../Statements/VolIIF.lean#L279) | [proof](../Results/VolIIF.lean#L665) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.convZero`](../Statements/VolIIF.lean#L285) | [proof](../Results/VolIIF.lean#L674) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.convStep`](../Statements/VolIIF.lean#L287) | [proof](../Results/VolIIF.lean#L682) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.vandermonde`](../Statements/VolIIF.lean#L290) | [proof](../Results/VolIIF.lean#L689) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.totalMass30`](../Statements/VolIIF.lean#L292) | [proof](../Results/VolIIF.lean#L698) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.ordered30`](../Statements/VolIIF.lean#L295) | [proof](../Results/VolIIF.lean#L705) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.clear26`](../Statements/VolIIF.lean#L302) | [proof](../Results/VolIIF.lean#L716) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.invariant26`](../Statements/VolIIF.lean#L305) | [proof](../Results/VolIIF.lean#L724) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.under26`](../Statements/VolIIF.lean#L309) | [proof](../Results/VolIIF.lean#L740) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.next26`](../Statements/VolIIF.lean#L313) | [proof](../Results/VolIIF.lean#L751) | `Classical.choice`, `Quot.sound`, `propext` |
| [`NewF.laguerreTail26`](../Statements/VolIIF.lean#L318) | [proof](../Results/VolIIF.lean#L767) | `Classical.choice`, `Quot.sound`, `propext` |

## Sensitivity

| Statement | Proof | Axioms |
|---|---|---|
| [`Sensitivity.perEdit`](../Statements/Sensitivity.lean#L7) | [proof](../Results/Sensitivity.lean#L7) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Sensitivity.envelope`](../Statements/Sensitivity.lean#L11) | [proof](../Results/Sensitivity.lean#L25) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Sensitivity.weightAtWitness`](../Statements/Sensitivity.lean#L16) | [proof](../Results/Sensitivity.lean#L40) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Sensitivity.editSum`](../Statements/Sensitivity.lean#L19) | [proof](../Results/Sensitivity.lean#L45) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Sensitivity.jointBound`](../Statements/Sensitivity.lean#L29) | [proof](../Results/Sensitivity.lean#L63) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Sensitivity.witnessEquality`](../Statements/Sensitivity.lean#L36) | [proof](../Results/Sensitivity.lean#L76) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Sensitivity.minimumEdits`](../Statements/Sensitivity.lean#L40) | [proof](../Results/Sensitivity.lean#L83) | `Classical.choice`, `Quot.sound`, `propext` |

## Poisson

| Statement | Proof | Axioms |
|---|---|---|
| [`Poisson.valuePlus`](../Statements/Poisson.lean#L19) | [proof](../Results/Poisson.lean#L19) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Poisson.valueScale`](../Statements/Poisson.lean#L21) | [proof](../Results/Poisson.lean#L27) | `propext` |
| [`Poisson.valueTimes`](../Statements/Poisson.lean#L24) | [proof](../Results/Poisson.lean#L34) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Poisson.valueRising`](../Statements/Poisson.lean#L34) | [proof](../Results/Poisson.lean#L48) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Poisson.blockChecks`](../Statements/Poisson.lean#L58) | [proof](../Results/Poisson.lean#L75) | none |
| [`Poisson.blockRatio`](../Statements/Poisson.lean#L62) | [proof](../Results/Poisson.lean#L79) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Poisson.monotoneBlock`](../Statements/Poisson.lean#L67) | [proof](../Results/Poisson.lean#L87) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Poisson.doublingEndpoints`](../Statements/Poisson.lean#L71) | [proof](../Results/Poisson.lean#L103) | none |
| [`Poisson.sharperUpper`](../Statements/Poisson.lean#L74) | [proof](../Results/Poisson.lean#L106) | none |

## Tree

| Statement | Proof | Axioms |
|---|---|---|
| [`Tree.leafLaw`](../Statements/Tree.lean#L22) | [proof](../Results/Tree.lean#L22) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tree.chordIdentity`](../Statements/Tree.lean#L27) | [proof](../Results/Tree.lean#L35) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tree.extreme`](../Statements/Tree.lean#L30) | [proof](../Results/Tree.lean#L42) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tree.chord`](../Statements/Tree.lean#L33) | [proof](../Results/Tree.lean#L49) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tree.strictChord`](../Statements/Tree.lean#L36) | [proof](../Results/Tree.lean#L65) | `Classical.choice`, `Quot.sound`, `propext` |

## Chord

| Statement | Proof | Axioms |
|---|---|---|
| [`Chord.chordFactor`](../Statements/Chord.lean#L8) | [proof](../Results/Chord.lean#L8) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Chord.chordBound`](../Statements/Chord.lean#L12) | [proof](../Results/Chord.lean#L20) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Chord.thresholdRound`](../Statements/Chord.lean#L15) | [proof](../Results/Chord.lean#L29) | none |

## Intervals

| Statement | Proof | Axioms |
|---|---|---|
| [`Intervals.covered`](../Statements/Intervals.lean#L135) | [proof](../Results/Intervals.lean#L135) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Intervals.allLowerIndices`](../Statements/Intervals.lean#L139) | [proof](../Results/Intervals.lean#L153) | none |
| [`Intervals.allLeafIntervals`](../Statements/Intervals.lean#L143) | [proof](../Results/Intervals.lean#L157) | none |
| [`Intervals.allUpperIndices`](../Statements/Intervals.lean#L146) | [proof](../Results/Intervals.lean#L160) | none |
| [`Intervals.allUpperBounds`](../Statements/Intervals.lean#L155) | [proof](../Results/Intervals.lean#L169) | none |
| [`Intervals.upperBoundAt`](../Statements/Intervals.lean#L157) | [proof](../Results/Intervals.lean#L171) | `Quot.sound`, `propext` |
| [`Intervals.allLowerCovers`](../Statements/Intervals.lean#L160) | [proof](../Results/Intervals.lean#L175) | `Classical.choice`, `Quot.sound`, `propext` |

## Words

| Statement | Proof | Axioms |
|---|---|---|
| [`Words.sqNonneg`](../Statements/Words.lean#L3) | [proof](../Results/Words.lean#L3) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.pair29`](../Statements/Words.lean#L26) | [proof](../Results/Words.lean#L29) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.stepNorm`](../Statements/Words.lean#L28) | [proof](../Results/Words.lean#L34) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.wordNorm`](../Statements/Words.lean#L30) | [proof](../Results/Words.lean#L50) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.oddNonsquare`](../Statements/Words.lean#L32) | [proof](../Results/Words.lean#L55) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.divSq`](../Statements/Words.lean#L34) | [proof](../Results/Words.lean#L69) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.oddRelation`](../Statements/Words.lean#L39) | [proof](../Results/Words.lean#L84) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Words.sameSign`](../Statements/Words.lean#L42) | [proof](../Results/Words.lean#L102) | `Classical.choice`, `Quot.sound`, `propext` |

## Tails

| Statement | Proof | Axioms |
|---|---|---|
| [`Tails.adjacent`](../Statements/Tails.lean#L13) | [proof](../Results/Tails.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tails.memoryTail`](../Statements/Tails.lean#L16) | [proof](../Results/Tails.lean#L33) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tails.intensityRow`](../Statements/Tails.lean#L26) | [proof](../Results/Tails.lean#L50) | `Classical.choice`, `propext` |
| [`Tails.intensityFrob`](../Statements/Tails.lean#L31) | [proof](../Results/Tails.lean#L62) | `Classical.choice`, `propext` |
| [`Tails.nonnegativeSquare`](../Statements/Tails.lean#L36) | [proof](../Results/Tails.lean#L75) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tails.totalWeighted`](../Statements/Tails.lean#L38) | [proof](../Results/Tails.lean#L81) | `propext` |
| [`Tails.totalMonotone`](../Statements/Tails.lean#L41) | [proof](../Results/Tails.lean#L89) | `propext` |
| [`Tails.pairCS`](../Statements/Tails.lean#L44) | [proof](../Results/Tails.lean#L97) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tails.finiteCS`](../Statements/Tails.lean#L46) | [proof](../Results/Tails.lean#L105) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Tails.tailEnergy`](../Statements/Tails.lean#L48) | [proof](../Results/Tails.lean#L114) | `Classical.choice`, `Quot.sound`, `propext` |

## Direction

| Statement | Proof | Axioms |
|---|---|---|
| [`Direction.exponentialPartialSum`](../Statements/Direction.lean#L5) | [proof](../Results/Direction.lean#L5) | none |
| [`Direction.margin`](../Statements/Direction.lean#L8) | [proof](../Results/Direction.lean#L7) | none |
| [`Direction.forced`](../Statements/Direction.lean#L10) | [proof](../Results/Direction.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |

## Switch

| Statement | Proof | Axioms |
|---|---|---|
| [`Switch.switchRoots`](../Statements/Switch.lean#L12) | [proof](../Results/Switch.lean#L12) | none |
| [`Switch.switchSigns`](../Statements/Switch.lean#L23) | [proof](../Results/Switch.lean#L23) | none |
| [`Switch.cubicStrict`](../Statements/Switch.lean#L27) | [proof](../Results/Switch.lean#L29) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Switch.qOneEliminated`](../Statements/Switch.lean#L30) | [proof](../Results/Switch.lean#L38) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Switch.sixWitness`](../Statements/Switch.lean#L33) | [proof](../Results/Switch.lean#L41) | none |

## Moments

| Statement | Proof | Axioms |
|---|---|---|
| [`Moments.tilted`](../Statements/Moments.lean#L9) | [proof](../Results/Moments.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.repairFormula`](../Statements/Moments.lean#L17) | [proof](../Results/Moments.lean#L23) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.exactPower`](../Statements/Moments.lean#L20) | [proof](../Results/Moments.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.repairPositive`](../Statements/Moments.lean#L24) | [proof](../Results/Moments.lean#L47) | `Quot.sound`, `propext` |
| [`Moments.dotCongr`](../Statements/Moments.lean#L34) | [proof](../Results/Moments.lean#L60) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.dotZero`](../Statements/Moments.lean#L37) | [proof](../Results/Moments.lean#L66) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.crossDot`](../Statements/Moments.lean#L40) | [proof](../Results/Moments.lean#L73) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.missingDirection`](../Statements/Moments.lean#L43) | [proof](../Results/Moments.lean#L82) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.sqPositive`](../Statements/Moments.lean#L46) | [proof](../Results/Moments.lean#L126) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.normPositive`](../Statements/Moments.lean#L48) | [proof](../Results/Moments.lean#L134) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Moments.gramObstruction`](../Statements/Moments.lean#L54) | [proof](../Results/Moments.lean#L150) | `Classical.choice`, `Quot.sound`, `propext` |

## Dyadic

| Statement | Proof | Axioms |
|---|---|---|
| [`CoreDyadicProofs.recoil_num_closed_form`](../Statements/Dyadic.lean#L15) | [proof](../Results/Dyadic.lean#L15) | `Classical.choice`, `Quot.sound`, `propext` |
| [`CoreDyadicProofs.alt_sign_pm_one`](../Statements/Dyadic.lean#L18) | [proof](../Results/Dyadic.lean#L23) | `propext` |
| [`CoreDyadicProofs.recoil_residual_sq_one`](../Statements/Dyadic.lean#L20) | [proof](../Results/Dyadic.lean#L34) | `Classical.choice`, `Quot.sound`, `propext` |
| [`CoreDyadicProofs.recoil_exact_first_four_levels`](../Statements/Dyadic.lean#L23) | [proof](../Results/Dyadic.lean#L44) | none |
| [`CoreDyadicProofs.optimal_depth_band_2_to_4`](../Statements/Dyadic.lean#L32) | [proof](../Results/Dyadic.lean#L54) | none |

## QuantumMatrices

| Statement | Proof | Axioms |
|---|---|---|
| [`QuantumMatrices.Mat.allFinGo_sound`](../Statements/QuantumMatrices.lean#L69) | [proof](../Results/QuantumMatrices.lean#L69) | `propext` |
| [`QuantumMatrices.Mat.matEq_sound`](../Statements/QuantumMatrices.lean#L75) | [proof](../Results/QuantumMatrices.lean#L84) | `propext` |
| [`QuantumMatrices.chiralityS_hermitian`](../Statements/QuantumMatrices.lean#L113) | [proof](../Results/QuantumMatrices.lean#L126) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.chiralityS_cubic`](../Statements/QuantumMatrices.lean#L115) | [proof](../Results/QuantumMatrices.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.chiralityS_trace_sq`](../Statements/QuantumMatrices.lean#L118) | [proof](../Results/QuantumMatrices.lean#L133) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.chiralityS_pt_hermitian`](../Statements/QuantumMatrices.lean#L121) | [proof](../Results/QuantumMatrices.lean#L137) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.chiralityS_pt_cubic`](../Statements/QuantumMatrices.lean#L124) | [proof](../Results/QuantumMatrices.lean#L151) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.chiralityS_product_readout`](../Statements/QuantumMatrices.lean#L129) | [proof](../Results/QuantumMatrices.lean#L173) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_xxx`](../Statements/QuantumMatrices.lean#L142) | [proof](../Results/QuantumMatrices.lean#L187) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_yyy`](../Statements/QuantumMatrices.lean#L144) | [proof](../Results/QuantumMatrices.lean#L188) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_zzz`](../Statements/QuantumMatrices.lean#L146) | [proof](../Results/QuantumMatrices.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_xxy`](../Statements/QuantumMatrices.lean#L151) | [proof](../Results/QuantumMatrices.lean#L194) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_xxz`](../Statements/QuantumMatrices.lean#L153) | [proof](../Results/QuantumMatrices.lean#L195) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_yyx`](../Statements/QuantumMatrices.lean#L155) | [proof](../Results/QuantumMatrices.lean#L196) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_yyz`](../Statements/QuantumMatrices.lean#L157) | [proof](../Results/QuantumMatrices.lean#L197) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_zzx`](../Statements/QuantumMatrices.lean#L159) | [proof](../Results/QuantumMatrices.lean#L198) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_zzy`](../Statements/QuantumMatrices.lean#L161) | [proof](../Results/QuantumMatrices.lean#L199) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.condK_monomial_xyz`](../Statements/QuantumMatrices.lean#L169) | [proof](../Results/QuantumMatrices.lean#L207) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starA_sq`](../Statements/QuantumMatrices.lean#L177) | [proof](../Results/QuantumMatrices.lean#L215) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starB_sq`](../Statements/QuantumMatrices.lean#L179) | [proof](../Results/QuantumMatrices.lean#L216) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starG_sq`](../Statements/QuantumMatrices.lean#L181) | [proof](../Results/QuantumMatrices.lean#L217) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starA_B_anticomm`](../Statements/QuantumMatrices.lean#L183) | [proof](../Results/QuantumMatrices.lean#L219) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starG_A_anticomm`](../Statements/QuantumMatrices.lean#L186) | [proof](../Results/QuantumMatrices.lean#L223) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starG_B_anticomm`](../Statements/QuantumMatrices.lean#L189) | [proof](../Results/QuantumMatrices.lean#L227) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.starG_A_commutator`](../Statements/QuantumMatrices.lean#L192) | [proof](../Results/QuantumMatrices.lean#L231) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_n3_inner_conj_AA`](../Statements/QuantumMatrices.lean#L197) | [proof](../Results/QuantumMatrices.lean#L237) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_n3_inner_conj_GG`](../Statements/QuantumMatrices.lean#L200) | [proof](../Results/QuantumMatrices.lean#L241) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_n3_inner_conj_AG`](../Statements/QuantumMatrices.lean#L203) | [proof](../Results/QuantumMatrices.lean#L245) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_n3_outer_conj_exact_reveal`](../Statements/QuantumMatrices.lean#L207) | [proof](../Results/QuantumMatrices.lean#L250) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_n4_cone_frequency_lock`](../Statements/QuantumMatrices.lean#L212) | [proof](../Results/QuantumMatrices.lean#L256) | `propext` |
| [`QuantumMatrices.two_qubit_bell_width_pos_det`](../Statements/QuantumMatrices.lean#L215) | [proof](../Results/QuantumMatrices.lean#L260) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.two_qubit_bell_width_neg_det`](../Statements/QuantumMatrices.lean#L222) | [proof](../Results/QuantumMatrices.lean#L268) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.sq_nonneg`](../Statements/QuantumMatrices.lean#L229) | [proof](../Results/QuantumMatrices.lean#L276) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_pi_over_8_core_identity`](../Statements/QuantumMatrices.lean#L231) | [proof](../Results/QuantumMatrices.lean#L284) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.star_pi_over_8_core_nonneg`](../Statements/QuantumMatrices.lean#L236) | [proof](../Results/QuantumMatrices.lean#L290) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.fourier_sin_telescoping_step`](../Statements/QuantumMatrices.lean#L240) | [proof](../Results/QuantumMatrices.lean#L298) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.listSum_map_const_mul`](../Statements/QuantumMatrices.lean#L247) | [proof](../Results/QuantumMatrices.lean#L306) | `propext` |
| [`QuantumMatrices.listSum_add_map`](../Statements/QuantumMatrices.lean#L250) | [proof](../Results/QuantumMatrices.lean#L312) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.double_sum_prod_eq_sq`](../Statements/QuantumMatrices.lean#L253) | [proof](../Results/QuantumMatrices.lean#L318) | `propext` |
| [`QuantumMatrices.fourier_cos_kernel_nonneg`](../Statements/QuantumMatrices.lean#L256) | [proof](../Results/QuantumMatrices.lean#L330) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.cauchy_binet_amgm`](../Statements/QuantumMatrices.lean#L261) | [proof](../Results/QuantumMatrices.lean#L355) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.L1_block_step_horizontal`](../Statements/QuantumMatrices.lean#L264) | [proof](../Results/QuantumMatrices.lean#L360) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.L1_block_step_vertical`](../Statements/QuantumMatrices.lean#L269) | [proof](../Results/QuantumMatrices.lean#L389) | `Classical.choice`, `Quot.sound`, `propext` |
| [`QuantumMatrices.suffixSum_flipBit`](../Statements/QuantumMatrices.lean#L287) | [proof](../Results/QuantumMatrices.lean#L408) | `Classical.choice`, `Quot.sound`, `propext` |

## TwoGraphs

| Statement | Proof | Axioms |
|---|---|---|
| [`TwoGraphs.constSum`](../Statements/TwoGraphs.lean#L63) | [proof](../Results/TwoGraphs.lean#L63) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.splitSum`](../Statements/TwoGraphs.lean#L65) | [proof](../Results/TwoGraphs.lean#L69) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.factor`](../Statements/TwoGraphs.lean#L68) | [proof](../Results/TwoGraphs.lean#L76) | `propext` |
| [`TwoGraphs.swap`](../Statements/TwoGraphs.lean#L71) | [proof](../Results/TwoGraphs.lean#L83) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.sumMono`](../Statements/TwoGraphs.lean#L74) | [proof](../Results/TwoGraphs.lean#L91) | none |
| [`TwoGraphs.singleton`](../Statements/TwoGraphs.lean#L77) | [proof](../Results/TwoGraphs.lean#L96) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.sumFilter`](../Statements/TwoGraphs.lean#L80) | [proof](../Results/TwoGraphs.lean#L106) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.gridAdd`](../Statements/TwoGraphs.lean#L83) | [proof](../Results/TwoGraphs.lean#L112) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.gridFactor`](../Statements/TwoGraphs.lean#L86) | [proof](../Results/TwoGraphs.lean#L115) | `Quot.sound`, `propext` |
| [`TwoGraphs.gridConst`](../Statements/TwoGraphs.lean#L89) | [proof](../Results/TwoGraphs.lean#L118) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.gridMono`](../Statements/TwoGraphs.lean#L92) | [proof](../Results/TwoGraphs.lean#L121) | none |
| [`TwoGraphs.gridSwap`](../Statements/TwoGraphs.lean#L95) | [proof](../Results/TwoGraphs.lean#L124) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.exchange`](../Statements/TwoGraphs.lean#L98) | [proof](../Results/TwoGraphs.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.dot`](../Statements/TwoGraphs.lean#L102) | [proof](../Results/TwoGraphs.lean#L136) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.normalized`](../Statements/TwoGraphs.lean#L105) | [proof](../Results/TwoGraphs.lean#L147) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.undo`](../Statements/TwoGraphs.lean#L108) | [proof](../Results/TwoGraphs.lean#L166) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.matchAt`](../Statements/TwoGraphs.lean#L111) | [proof](../Results/TwoGraphs.lean#L169) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.pairTies`](../Statements/TwoGraphs.lean#L115) | [proof](../Results/TwoGraphs.lean#L175) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.reflectSum`](../Statements/TwoGraphs.lean#L117) | [proof](../Results/TwoGraphs.lean#L179) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.rootCount`](../Statements/TwoGraphs.lean#L120) | [proof](../Results/TwoGraphs.lean#L195) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.fits`](../Statements/TwoGraphs.lean#L123) | [proof](../Results/TwoGraphs.lean#L209) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.intersection`](../Statements/TwoGraphs.lean#L125) | [proof](../Results/TwoGraphs.lean#L214) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.overlapBound`](../Statements/TwoGraphs.lean#L128) | [proof](../Results/TwoGraphs.lean#L232) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.rearrange`](../Statements/TwoGraphs.lean#L131) | [proof](../Results/TwoGraphs.lean#L237) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.aggregate`](../Statements/TwoGraphs.lean#L135) | [proof](../Results/TwoGraphs.lean#L256) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.oneSmall`](../Statements/TwoGraphs.lean#L140) | [proof](../Results/TwoGraphs.lean#L270) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.targetMass`](../Statements/TwoGraphs.lean#L143) | [proof](../Results/TwoGraphs.lean#L282) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.lower`](../Statements/TwoGraphs.lean#L146) | [proof](../Results/TwoGraphs.lean#L288) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.mixer`](../Statements/TwoGraphs.lean#L150) | [proof](../Results/TwoGraphs.lean#L298) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.preimage`](../Statements/TwoGraphs.lean#L153) | [proof](../Results/TwoGraphs.lean#L308) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.mixedOutput`](../Statements/TwoGraphs.lean#L157) | [proof](../Results/TwoGraphs.lean#L325) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.retainedExact`](../Statements/TwoGraphs.lean#L161) | [proof](../Results/TwoGraphs.lean#L332) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.retained`](../Statements/TwoGraphs.lean#L165) | [proof](../Results/TwoGraphs.lean#L344) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.outMass`](../Statements/TwoGraphs.lean#L168) | [proof](../Results/TwoGraphs.lean#L349) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.complement`](../Statements/TwoGraphs.lean#L174) | [proof](../Results/TwoGraphs.lean#L358) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.eventDom`](../Statements/TwoGraphs.lean#L177) | [proof](../Results/TwoGraphs.lean#L365) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.losses`](../Statements/TwoGraphs.lean#L180) | [proof](../Results/TwoGraphs.lean#L372) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.upper`](../Statements/TwoGraphs.lean#L187) | [proof](../Results/TwoGraphs.lean#L395) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.existsOptimal`](../Statements/TwoGraphs.lean#L190) | [proof](../Results/TwoGraphs.lean#L400) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.ringGap`](../Statements/TwoGraphs.lean#L192) | [proof](../Results/TwoGraphs.lean#L420) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.fieldRoots`](../Statements/TwoGraphs.lean#L201) | [proof](../Results/TwoGraphs.lean#L431) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.fieldGap`](../Statements/TwoGraphs.lean#L203) | [proof](../Results/TwoGraphs.lean#L455) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.inverse101`](../Statements/TwoGraphs.lean#L213) | [proof](../Results/TwoGraphs.lean#L469) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.list101`](../Statements/TwoGraphs.lean#L215) | [proof](../Results/TwoGraphs.lean#L470) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.enumeration`](../Statements/TwoGraphs.lean#L218) | [proof](../Results/TwoGraphs.lean#L482) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.doubleCount`](../Statements/TwoGraphs.lean#L222) | [proof](../Results/TwoGraphs.lean#L501) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.example101`](../Statements/TwoGraphs.lean#L225) | [proof](../Results/TwoGraphs.lean#L508) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.example6`](../Statements/TwoGraphs.lean#L236) | [proof](../Results/TwoGraphs.lean#L527) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.wzero`](../Statements/TwoGraphs.lean#L249) | [proof](../Results/TwoGraphs.lean#L548) | none |
| [`TwoGraphs.wadd`](../Statements/TwoGraphs.lean#L251) | [proof](../Results/TwoGraphs.lean#L554) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.wswap`](../Statements/TwoGraphs.lean#L254) | [proof](../Results/TwoGraphs.lean#L561) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.planeSwap`](../Statements/TwoGraphs.lean#L257) | [proof](../Results/TwoGraphs.lean#L569) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.planeExchange`](../Statements/TwoGraphs.lean#L260) | [proof](../Results/TwoGraphs.lean#L574) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.wcopies`](../Statements/TwoGraphs.lean#L263) | [proof](../Results/TwoGraphs.lean#L580) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.planeCopies`](../Statements/TwoGraphs.lean#L266) | [proof](../Results/TwoGraphs.lean#L590) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.wscale`](../Statements/TwoGraphs.lean#L269) | [proof](../Results/TwoGraphs.lean#L593) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.wmono`](../Statements/TwoGraphs.lean#L274) | [proof](../Results/TwoGraphs.lean#L602) | `propext` |
| [`TwoGraphs.wstrict`](../Statements/TwoGraphs.lean#L277) | [proof](../Results/TwoGraphs.lean#L607) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.planeMono`](../Statements/TwoGraphs.lean#L281) | [proof](../Results/TwoGraphs.lean#L617) | `propext` |
| [`TwoGraphs.planeStrict`](../Statements/TwoGraphs.lean#L284) | [proof](../Results/TwoGraphs.lean#L620) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.scaleMono`](../Statements/TwoGraphs.lean#L288) | [proof](../Results/TwoGraphs.lean#L624) | `propext` |
| [`TwoGraphs.groupWeights`](../Statements/TwoGraphs.lean#L292) | [proof](../Results/TwoGraphs.lean#L633) | `Classical.choice`, `Quot.sound`, `propext` |
| [`TwoGraphs.arbitraryWeights`](../Statements/TwoGraphs.lean#L296) | [proof](../Results/TwoGraphs.lean#L647) | `Classical.choice`, `Quot.sound`, `propext` |

## ThreeTosses

| Statement | Proof | Axioms |
|---|---|---|
| [`ThreeTosses.branch`](../Statements/ThreeTosses.lean#L52) | [proof](../Results/ThreeTosses.lean#L52) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.rangeThree`](../Statements/ThreeTosses.lean#L55) | [proof](../Results/ThreeTosses.lean#L55) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.fourBound`](../Statements/ThreeTosses.lean#L58) | [proof](../Results/ThreeTosses.lean#L58) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.splitDiff`](../Statements/ThreeTosses.lean#L62) | [proof](../Results/ThreeTosses.lean#L62) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.flipDiff`](../Statements/ThreeTosses.lean#L65) | [proof](../Results/ThreeTosses.lean#L69) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.expand`](../Statements/ThreeTosses.lean#L68) | [proof](../Results/ThreeTosses.lean#L78) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.faceEq`](../Statements/ThreeTosses.lean#L73) | [proof](../Results/ThreeTosses.lean#L83) | `propext` |
| [`ThreeTosses.mixed`](../Statements/ThreeTosses.lean#L76) | [proof](../Results/ThreeTosses.lean#L86) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.pureGap`](../Statements/ThreeTosses.lean#L79) | [proof](../Results/ThreeTosses.lean#L93) | `Quot.sound`, `propext` |
| [`ThreeTosses.firstSwap`](../Statements/ThreeTosses.lean#L82) | [proof](../Results/ThreeTosses.lean#L97) | `Quot.sound`, `propext` |
| [`ThreeTosses.lastSwap`](../Statements/ThreeTosses.lean#L85) | [proof](../Results/ThreeTosses.lean#L103) | `Quot.sound`, `propext` |
| [`ThreeTosses.extendFirst`](../Statements/ThreeTosses.lean#L88) | [proof](../Results/ThreeTosses.lean#L109) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.extendSecond`](../Statements/ThreeTosses.lean#L91) | [proof](../Results/ThreeTosses.lean#L112) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.repeated`](../Statements/ThreeTosses.lean#L94) | [proof](../Results/ThreeTosses.lean#L119) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.purePair`](../Statements/ThreeTosses.lean#L98) | [proof](../Results/ThreeTosses.lean#L126) | `Quot.sound`, `propext` |
| [`ThreeTosses.repeatBound`](../Statements/ThreeTosses.lean#L101) | [proof](../Results/ThreeTosses.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.switchBound`](../Statements/ThreeTosses.lean#L104) | [proof](../Results/ThreeTosses.lean#L138) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.rowBound`](../Statements/ThreeTosses.lean#L110) | [proof](../Results/ThreeTosses.lean#L149) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.scale`](../Statements/ThreeTosses.lean#L114) | [proof](../Results/ThreeTosses.lean#L166) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.policyBound`](../Statements/ThreeTosses.lean#L118) | [proof](../Results/ThreeTosses.lean#L170) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.fixedScore`](../Statements/ThreeTosses.lean#L121) | [proof](../Results/ThreeTosses.lean#L179) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.upper`](../Statements/ThreeTosses.lean#L124) | [proof](../Results/ThreeTosses.lean#L183) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.gridValid`](../Statements/ThreeTosses.lean#L127) | [proof](../Results/ThreeTosses.lean#L198) | `Classical.choice`, `Quot.sound`, `propext` |
| [`ThreeTosses.gridScores`](../Statements/ThreeTosses.lean#L130) | [proof](../Results/ThreeTosses.lean#L204) | none |
| [`ThreeTosses.sharp`](../Statements/ThreeTosses.lean#L135) | [proof](../Results/ThreeTosses.lean#L211) | `Classical.choice`, `Quot.sound`, `propext` |

## Schedules

| Statement | Proof | Axioms |
|---|---|---|
| [`Schedules.totAdd`](../Statements/Schedules.lean#L5) | [proof](../Results/Schedules.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.totScale`](../Statements/Schedules.lean#L8) | [proof](../Results/Schedules.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.totNat`](../Statements/Schedules.lean#L11) | [proof](../Results/Schedules.lean#L21) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.square`](../Statements/Schedules.lean#L14) | [proof](../Results/Schedules.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.totSub`](../Statements/Schedules.lean#L18) | [proof](../Results/Schedules.lean#L42) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.totConst`](../Statements/Schedules.lean#L21) | [proof](../Results/Schedules.lean#L50) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.shortForced`](../Statements/Schedules.lean#L24) | [proof](../Results/Schedules.lean#L59) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.wordPoint`](../Statements/Schedules.lean#L33) | [proof](../Results/Schedules.lean#L79) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.wordMean`](../Statements/Schedules.lean#L36) | [proof](../Results/Schedules.lean#L86) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.pathPoint`](../Statements/Schedules.lean#L48) | [proof](../Results/Schedules.lean#L103) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.totEq`](../Statements/Schedules.lean#L51) | [proof](../Results/Schedules.lean#L111) | `Quot.sound`, `propext` |
| [`Schedules.matchingPath`](../Statements/Schedules.lean#L54) | [proof](../Results/Schedules.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Schedules.oneSwitch`](../Statements/Schedules.lean#L60) | [proof](../Results/Schedules.lean#L142) | `Classical.choice`, `Quot.sound`, `propext` |

## Walks

| Statement | Proof | Axioms |
|---|---|---|
| [`Walks.walk_bound`](../Statements/Walks.lean#L7) | [proof](../Results/Walks.lean#L7) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Walks.first_walk`](../Statements/Walks.lean#L13) | [proof](../Results/Walks.lean#L26) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Walks.first_walk_attained`](../Statements/Walks.lean#L18) | [proof](../Results/Walks.lean#L45) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Walks.parity2`](../Statements/Walks.lean#L30) | [proof](../Results/Walks.lean#L67) | none |

## Cutoff

| Statement | Proof | Axioms |
|---|---|---|
| [`Cutoff.monotone`](../Statements/Cutoff.lean#L13) | [proof](../Results/Cutoff.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Cutoff.fullRings`](../Statements/Cutoff.lean#L20) | [proof](../Results/Cutoff.lean#L22) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Cutoff.finalRing`](../Statements/Cutoff.lean#L22) | [proof](../Results/Cutoff.lean#L27) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Cutoff.cutoff`](../Statements/Cutoff.lean#L28) | [proof](../Results/Cutoff.lean#L36) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Cutoff.rank27`](../Statements/Cutoff.lean#L31) | [proof](../Results/Cutoff.lean#L49) | `Classical.choice`, `Quot.sound`, `propext` |

## Compilation

| Statement | Proof | Axioms |
|---|---|---|
| [`AmortizedDevelopmentalCompilation.thm_d1_three_regime_habit_hesitation_coast`](../Statements/Compilation.lean#L14) | [proof](../Results/Compilation.lean#L14) | `Classical.choice`, `Quot.sound`, `propext` |
| [`AmortizedDevelopmentalCompilation.thm_d2_endogenous_critical_period_and_back_to_front`](../Statements/Compilation.lean#L32) | [proof](../Results/Compilation.lean#L49) | `Classical.choice`, `Quot.sound`, `propext` |
| [`AmortizedDevelopmentalCompilation.thm_d3_strategic_substitutes_derives_dyadic_recoil`](../Statements/Compilation.lean#L47) | [proof](../Results/Compilation.lean#L98) | `Classical.choice`, `Quot.sound`, `propext` |
| [`AmortizedDevelopmentalCompilation.thm_d4_bidirectional_grounding_geometric_decay`](../Statements/Compilation.lean#L54) | [proof](../Results/Compilation.lean#L113) | `Classical.choice`, `Quot.sound`, `propext` |

## Development

| Statement | Proof | Axioms |
|---|---|---|
| [`DevelopmentalCriticalPeriods.paper1_two_stage_cauchy_schwarz_defect`](../Statements/Development.lean#L5) | [proof](../Results/Development.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper1_two_stage_quadratic_bound`](../Statements/Development.lean#L10) | [proof](../Results/Development.lean#L14) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.sum_range_pos_of_pos`](../Statements/Development.lean#L14) | [proof](../Results/Development.lean#L22) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper1_m_stage_quadratic_bottleneck`](../Statements/Development.lean#L17) | [proof](../Results/Development.lean#L31) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper1_optimal_maturation_decomposition`](../Statements/Development.lean#L22) | [proof](../Results/Development.lean#L92) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper1_optimal_maturation_global_max`](../Statements/Development.lean#L27) | [proof](../Results/Development.lean#L100) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper1_elasticity_halving_and_50_50_ceiling`](../Statements/Development.lean#L32) | [proof](../Results/Development.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper1_power_law_benchmark_ratios`](../Statements/Development.lean#L42) | [proof](../Results/Development.lean#L146) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper2_dyadic_recoil_closed_form`](../Statements/Development.lean#L52) | [proof](../Results/Development.lean#L158) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper2_dyadic_recoil_exact_levels`](../Statements/Development.lean#L55) | [proof](../Results/Development.lean#L167) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.neg_half_pow_sq`](../Statements/Development.lean#L61) | [proof](../Results/Development.lean#L175) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper2_dyadic_quadratic_regret_4_inv_L`](../Statements/Development.lean#L63) | [proof](../Results/Development.lean#L179) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper2_marginal_step_criterion`](../Statements/Development.lean#L69) | [proof](../Results/Development.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper2_optimal_depth_trapped_in_2_to_4`](../Statements/Development.lean#L73) | [proof](../Results/Development.lean#L195) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper3_uninsulated_crosstalk_concentration`](../Statements/Development.lean#L83) | [proof](../Results/Development.lean#L210) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper3_insulated_zero_child_interference`](../Statements/Development.lean#L88) | [proof](../Results/Development.lean#L246) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper3_insulated_interior_optimum`](../Statements/Development.lean#L97) | [proof](../Results/Development.lean#L256) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper3_low_novelty_corner_100_0`](../Statements/Development.lean#L109) | [proof](../Results/Development.lean#L307) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DevelopmentalCriticalPeriods.paper3_back_to_front_dominates_uniform`](../Statements/Development.lean#L115) | [proof](../Results/Development.lean#L324) | `Classical.choice`, `Quot.sound`, `propext` |

## DualScale

| Statement | Proof | Axioms |
|---|---|---|
| [`DualScaleEmotionTokenizer.thm1_dual_scale_pythagorean_loss`](../Statements/DualScale.lean#L5) | [proof](../Results/DualScale.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DualScaleEmotionTokenizer.thm2_unverified_imagination_misalignment_inflation`](../Statements/DualScale.lean#L12) | [proof](../Results/DualScale.lean#L25) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DualScaleEmotionTokenizer.thm3_dual_reality_loss_difference_isolates_true_advantage`](../Statements/DualScale.lean#L19) | [proof](../Results/DualScale.lean#L37) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DualScaleEmotionTokenizer.thm4_optimal_tokenizer_scales_with_model_budget`](../Statements/DualScale.lean#L33) | [proof](../Results/DualScale.lean#L52) | `Classical.choice`, `Quot.sound`, `propext` |

## Knapsack

| Statement | Proof | Axioms |
|---|---|---|
| [`PessimisticLCBTokenCompiler.darts_internal_confidence_minimax_floor`](../Statements/Knapsack.lean#L5) | [proof](../Results/Knapsack.lean#L5) | `Classical.choice`, `Quot.sound`, `propext` |
| [`PessimisticLCBTokenCompiler.pessimistic_lcb_knapsack_safety_and_support_localization`](../Statements/Knapsack.lean#L12) | [proof](../Results/Knapsack.lean#L23) | `Classical.choice`, `Quot.sound`, `propext` |
| [`PessimisticLCBTokenCompiler.finset_range_cauchy_schwarz`](../Statements/Knapsack.lean#L25) | [proof](../Results/Knapsack.lean#L73) | `Classical.choice`, `Quot.sound`, `propext` |
| [`PessimisticLCBTokenCompiler.simplex_sparse_bernstein_sqrt_K_regret`](../Statements/Knapsack.lean#L30) | [proof](../Results/Knapsack.lean#L117) | `Classical.choice`, `Quot.sound`, `propext` |

## DecisionAlgebra

| Statement | Proof | Axioms |
|---|---|---|
| [`DecisionAlgebra.c20_binary_agreement_identity`](../Statements/DecisionAlgebra.lean#L15) | [proof](../Results/DecisionAlgebra.lean#L15) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.c20_multiclass_precision_shift`](../Statements/DecisionAlgebra.lean#L23) | [proof](../Results/DecisionAlgebra.lean#L24) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.c21_c27_binary_trio_two_for_one`](../Statements/DecisionAlgebra.lean#L27) | [proof](../Results/DecisionAlgebra.lean#L29) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.c21_trio_kernel_structure`](../Statements/DecisionAlgebra.lean#L33) | [proof](../Results/DecisionAlgebra.lean#L36) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.c31_c32_silent_zero_error_ratio`](../Statements/DecisionAlgebra.lean#L40) | [proof](../Results/DecisionAlgebra.lean#L44) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.c31_frontier_marginal_slopes`](../Statements/DecisionAlgebra.lean#L43) | [proof](../Results/DecisionAlgebra.lean#L48) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d122b_singleton_threshold_iff`](../Statements/DecisionAlgebra.lean#L49) | [proof](../Results/DecisionAlgebra.lean#L55) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d111_four_vs_five_class_boundary`](../Statements/DecisionAlgebra.lean#L53) | [proof](../Results/DecisionAlgebra.lean#L63) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d127_interior_mixture_beats_all_vertices`](../Statements/DecisionAlgebra.lean#L57) | [proof](../Results/DecisionAlgebra.lean#L68) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d274_d275_occupancy_likelihood_invariance`](../Statements/DecisionAlgebra.lean#L65) | [proof](../Results/DecisionAlgebra.lean#L77) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d139_prefix_mean_logprob_bound`](../Statements/DecisionAlgebra.lean#L70) | [proof](../Results/DecisionAlgebra.lean#L83) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d173_bicycle_lp_dual_certificate`](../Statements/DecisionAlgebra.lean#L78) | [proof](../Results/DecisionAlgebra.lean#L96) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d305_hausdorff_moment_endpoints`](../Statements/DecisionAlgebra.lean#L84) | [proof](../Results/DecisionAlgebra.lean#L103) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.d62_poset_comparison_doubling`](../Statements/DecisionAlgebra.lean#L89) | [proof](../Results/DecisionAlgebra.lean#L109) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.moment_parabola_gap`](../Statements/DecisionAlgebra.lean#L93) | [proof](../Results/DecisionAlgebra.lean#L119) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.seventh_moment_at_gauss`](../Statements/DecisionAlgebra.lean#L97) | [proof](../Results/DecisionAlgebra.lean#L123) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.predictive_bounds_from_localizers`](../Statements/DecisionAlgebra.lean#L101) | [proof](../Results/DecisionAlgebra.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.singleton_margin_from_bin_bound`](../Statements/DecisionAlgebra.lean#L108) | [proof](../Results/DecisionAlgebra.lean#L142) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.distinct_efforts_neutral`](../Statements/DecisionAlgebra.lean#L113) | [proof](../Results/DecisionAlgebra.lean#L148) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.mixed_prefix_margins`](../Statements/DecisionAlgebra.lean#L116) | [proof](../Results/DecisionAlgebra.lean#L151) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.four_item_fault_example`](../Statements/DecisionAlgebra.lean#L120) | [proof](../Results/DecisionAlgebra.lean#L155) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.extremal_prefix_certificate`](../Statements/DecisionAlgebra.lean#L123) | [proof](../Results/DecisionAlgebra.lean#L158) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.two_prefix_crossing_necessary`](../Statements/DecisionAlgebra.lean#L129) | [proof](../Results/DecisionAlgebra.lean#L163) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.two_prefix_crossing_sufficient`](../Statements/DecisionAlgebra.lean#L133) | [proof](../Results/DecisionAlgebra.lean#L171) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.two_linear_factor_parameters`](../Statements/DecisionAlgebra.lean#L138) | [proof](../Results/DecisionAlgebra.lean#L178) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.binary_pooled_diagonal`](../Statements/DecisionAlgebra.lean#L141) | [proof](../Results/DecisionAlgebra.lean#L187) | `Classical.choice`, `Quot.sound`, `propext` |
| [`DecisionAlgebra.nonuniform_two_visit_moments`](../Statements/DecisionAlgebra.lean#L145) | [proof](../Results/DecisionAlgebra.lean#L190) | `Classical.choice`, `Quot.sound`, `propext` |

## Bounds

| Statement | Proof | Axioms |
|---|---|---|
| [`GaussianEstimates.choose_le_two_pow'`](../Statements/Bounds.lean#L13) | [proof](../Results/Bounds.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`GaussianEstimates.factorial_two_mul_le`](../Statements/Bounds.lean#L15) | [proof](../Results/Bounds.lean#L21) | `Classical.choice`, `Quot.sound`, `propext` |
| [`GaussianEstimates.count_ratio`](../Statements/Bounds.lean#L17) | [proof](../Results/Bounds.lean#L31) | `Classical.choice`, `Quot.sound`, `propext` |
| [`GaussianEstimates.min_le_interp`](../Statements/Bounds.lean#L20) | [proof](../Results/Bounds.lean#L53) | `Classical.choice`, `Quot.sound`, `propext` |
| [`GaussianEstimates.beta_relvar_le`](../Statements/Bounds.lean#L23) | [proof](../Results/Bounds.lean#L71) | `Classical.choice`, `Quot.sound`, `propext` |
| [`GaussianEstimates.chernoff_algebra`](../Statements/Bounds.lean#L26) | [proof](../Results/Bounds.lean#L82) | `Classical.choice`, `Quot.sound`, `propext` |

## Case09Ineq

| Statement | Proof | Axioms |
|---|---|---|
| [`case09_factorial_two_mul_le`](../Statements/Case09Ineq.lean#L15) | [proof](../Results/Case09Ineq.lean#L15) | `Classical.choice`, `Quot.sound`, `propext` |
| [`case09_count_ratio`](../Statements/Case09Ineq.lean#L17) | [proof](../Results/Case09Ineq.lean#L25) | `Classical.choice`, `Quot.sound`, `propext` |
| [`case09_min_le_interp`](../Statements/Case09Ineq.lean#L20) | [proof](../Results/Case09Ineq.lean#L53) | `Classical.choice`, `Quot.sound`, `propext` |
| [`case09_beta_relvar_le`](../Statements/Case09Ineq.lean#L23) | [proof](../Results/Case09Ineq.lean#L71) | `Classical.choice`, `Quot.sound`, `propext` |
| [`case09_chernoff_algebra`](../Statements/Case09Ineq.lean#L26) | [proof](../Results/Case09Ineq.lean#L78) | `Classical.choice`, `Quot.sound`, `propext` |

## Replacement

| Statement | Proof | Axioms |
|---|---|---|
| [`Replacement.grouped_mass`](../Statements/Replacement.lean#L9) | [proof](../Results/Replacement.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Replacement.rare_outcome`](../Statements/Replacement.lean#L13) | [proof](../Results/Replacement.lean#L17) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Replacement.branch_dominance`](../Statements/Replacement.lean#L17) | [proof](../Results/Replacement.lean#L26) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Replacement.square_loss`](../Statements/Replacement.lean#L21) | [proof](../Results/Replacement.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Replacement.shift_average`](../Statements/Replacement.lean#L25) | [proof](../Results/Replacement.lean#L39) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Replacement.fallback`](../Statements/Replacement.lean#L31) | [proof](../Results/Replacement.lean#L53) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Replacement.pointwise`](../Statements/Replacement.lean#L37) | [proof](../Results/Replacement.lean#L63) | `Classical.choice`, `Quot.sound`, `propext` |

## StarRepair

| Statement | Proof | Axioms |
|---|---|---|
| [`StarRepair.low_range`](../Statements/StarRepair.lean#L9) | [proof](../Results/StarRepair.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`StarRepair.mass_budget`](../Statements/StarRepair.lean#L12) | [proof](../Results/StarRepair.lean#L15) | `Classical.choice`, `Quot.sound`, `propext` |
| [`StarRepair.singleton_bound`](../Statements/StarRepair.lean#L16) | [proof](../Results/StarRepair.lean#L26) | `Classical.choice`, `Quot.sound`, `propext` |
| [`StarRepair.plateau`](../Statements/StarRepair.lean#L20) | [proof](../Results/StarRepair.lean#L33) | `Classical.choice`, `Quot.sound`, `propext` |
| [`StarRepair.last_region`](../Statements/StarRepair.lean#L23) | [proof](../Results/StarRepair.lean#L39) | `Classical.choice`, `Quot.sound`, `propext` |
| [`StarRepair.mean_bound`](../Statements/StarRepair.lean#L26) | [proof](../Results/StarRepair.lean#L45) | `Classical.choice`, `Quot.sound`, `propext` |

## Occupancy.Basic

| Statement | Proof | Axioms |
|---|---|---|
| [`Occupancy.sig_eq`](../Statements/Occupancy/Basic.lean#L13) | [proof](../Results/Occupancy/Basic.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.one_sub_sig`](../Statements/Occupancy/Basic.lean#L15) | [proof](../Results/Occupancy/Basic.lean#L19) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sig_pos`](../Statements/Occupancy/Basic.lean#L17) | [proof](../Results/Occupancy/Basic.lean#L25) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.one_sub_sig_pos`](../Statements/Occupancy/Basic.lean#L19) | [proof](../Results/Occupancy/Basic.lean#L27) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sig_lt_one`](../Statements/Occupancy/Basic.lean#L21) | [proof](../Results/Occupancy/Basic.lean#L29) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sig_eq_mul_exp`](../Statements/Occupancy/Basic.lean#L23) | [proof](../Results/Occupancy/Basic.lean#L31) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sig_add_log`](../Statements/Occupancy/Basic.lean#L25) | [proof](../Results/Occupancy/Basic.lean#L34) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_add`](../Statements/Occupancy/Basic.lean#L30) | [proof](../Results/Occupancy/Basic.lean#L44) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_sub`](../Statements/Occupancy/Basic.lean#L32) | [proof](../Results/Occupancy/Basic.lean#L47) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_zero`](../Statements/Occupancy/Basic.lean#L34) | [proof](../Results/Occupancy/Basic.lean#L50) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.zero_dot`](../Statements/Occupancy/Basic.lean#L36) | [proof](../Results/Occupancy/Basic.lean#L52) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_comm`](../Statements/Occupancy/Basic.lean#L38) | [proof](../Results/Occupancy/Basic.lean#L54) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_sum`](../Statements/Occupancy/Basic.lean#L40) | [proof](../Results/Occupancy/Basic.lean#L57) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_smul`](../Statements/Occupancy/Basic.lean#L43) | [proof](../Results/Occupancy/Basic.lean#L62) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_single`](../Statements/Occupancy/Basic.lean#L46) | [proof](../Results/Occupancy/Basic.lean#L67) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.psi_def`](../Statements/Occupancy/Basic.lean#L90) | [proof](../Results/Occupancy/Basic.lean#L112) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.psi_pos`](../Statements/Occupancy/Basic.lean#L92) | [proof](../Results/Occupancy/Basic.lean#L114) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.psi_lt_one`](../Statements/Occupancy/Basic.lean#L94) | [proof](../Results/Occupancy/Basic.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.Qmiss_pos`](../Statements/Occupancy/Basic.lean#L96) | [proof](../Results/Occupancy/Basic.lean#L118) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.nDet_eq`](../Statements/Occupancy/Basic.lean#L98) | [proof](../Results/Occupancy/Basic.lean#L121) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.not_Hdet_iff`](../Statements/Occupancy/Basic.lean#L100) | [proof](../Results/Occupancy/Basic.lean#L126) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.nDet_of_not_Hdet`](../Statements/Occupancy/Basic.lean#L102) | [proof](../Results/Occupancy/Basic.lean#L129) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sEff_of_not_Hdet`](../Statements/Occupancy/Basic.lean#L104) | [proof](../Results/Occupancy/Basic.lean#L134) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.Hdet_iff_one_le`](../Statements/Occupancy/Basic.lean#L106) | [proof](../Results/Occupancy/Basic.lean#L140) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prod_sig_eq`](../Statements/Occupancy/Basic.lean#L108) | [proof](../Results/Occupancy/Basic.lean#L145) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.histProb_eq`](../Statements/Occupancy/Basic.lean#L113) | [proof](../Results/Occupancy/Basic.lean#L163) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLik_of_Hdet`](../Statements/Occupancy/Basic.lean#L116) | [proof](../Results/Occupancy/Basic.lean#L167) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLik_of_not_Hdet`](../Statements/Occupancy/Basic.lean#L120) | [proof](../Results/Occupancy/Basic.lean#L172) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLik_pos`](../Statements/Occupancy/Basic.lean#L123) | [proof](../Results/Occupancy/Basic.lean#L178) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.lik_pos`](../Statements/Occupancy/Basic.lean#L125) | [proof](../Results/Occupancy/Basic.lean#L186) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.log_siteLik`](../Statements/Occupancy/Basic.lean#L127) | [proof](../Results/Occupancy/Basic.lean#L189) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm1_loglik_decomp`](../Statements/Occupancy/Basic.lean#L133) | [proof](../Results/Occupancy/Basic.lean#L207) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.cls_eq_iff`](../Statements/Occupancy/Basic.lean#L157) | [proof](../Results/Occupancy/Basic.lean#L234) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.Qmiss_eq_of_map_eq`](../Statements/Occupancy/Basic.lean#L159) | [proof](../Results/Occupancy/Basic.lean#L237) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sum_mul_of_class_sums`](../Statements/Occupancy/Basic.lean#L162) | [proof](../Results/Occupancy/Basic.lean#L246) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm1_part1_suff`](../Statements/Occupancy/Basic.lean#L167) | [proof](../Results/Occupancy/Basic.lean#L267) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLik_eq_sum`](../Statements/Occupancy/Basic.lean#L180) | [proof](../Results/Occupancy/Basic.lean#L290) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.jointSite_ratio`](../Statements/Occupancy/Basic.lean#L183) | [proof](../Results/Occupancy/Basic.lean#L294) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.joint_all_true`](../Statements/Occupancy/Basic.lean#L188) | [proof](../Results/Occupancy/Basic.lean#L309) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.joint_all_true_pos`](../Statements/Occupancy/Basic.lean#L193) | [proof](../Results/Occupancy/Basic.lean#L318) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.detParam_α0`](../Statements/Occupancy/Basic.lean#L198) | [proof](../Results/Occupancy/Basic.lean#L327) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.detParam_α`](../Statements/Occupancy/Basic.lean#L200) | [proof](../Results/Occupancy/Basic.lean#L329) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.lin_const_zero`](../Statements/Occupancy/Basic.lean#L202) | [proof](../Results/Occupancy/Basic.lean#L331) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm1_part2`](../Statements/Occupancy/Basic.lean#L205) | [proof](../Results/Occupancy/Basic.lean#L339) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.ind_corrected`](../Statements/Occupancy/Basic.lean#L215) | [proof](../Results/Occupancy/Basic.lean#L427) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.nDet_corrected`](../Statements/Occupancy/Basic.lean#L218) | [proof](../Results/Occupancy/Basic.lean#L432) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sEff_corrected`](../Statements/Occupancy/Basic.lean#L222) | [proof](../Results/Occupancy/Basic.lean#L438) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.cor1`](../Statements/Occupancy/Basic.lean#L226) | [proof](../Results/Occupancy/Basic.lean#L445) | `Classical.choice`, `Quot.sound`, `propext` |

## Occupancy.Generic

| Statement | Proof | Axioms |
|---|---|---|
| [`Occupancy.exists_dot_ne`](../Statements/Occupancy/Generic.lean#L11) | [proof](../Results/Occupancy/Generic.lean#L11) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.exists_pos_eval_ne`](../Statements/Occupancy/Generic.lean#L14) | [proof](../Results/Occupancy/Generic.lean#L42) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.map_eq_of_injOn`](../Statements/Occupancy/Generic.lean#L17) | [proof](../Results/Occupancy/Generic.lean#L52) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.expPoly_eval`](../Statements/Occupancy/Generic.lean#L24) | [proof](../Results/Occupancy/Generic.lean#L66) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.expPoly_eval_zero`](../Statements/Occupancy/Generic.lean#L27) | [proof](../Results/Occupancy/Generic.lean#L75) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.expPoly_roots`](../Statements/Occupancy/Generic.lean#L29) | [proof](../Results/Occupancy/Generic.lean#L79) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.expPoly_inj`](../Statements/Occupancy/Generic.lean#L31) | [proof](../Results/Occupancy/Generic.lean#L92) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.expPoly_ne_zero`](../Statements/Occupancy/Generic.lean#L33) | [proof](../Results/Occupancy/Generic.lean#L98) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.effLin_eq`](../Statements/Occupancy/Generic.lean#L41) | [proof](../Results/Occupancy/Generic.lean#L110) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.card_effMS`](../Statements/Occupancy/Generic.lean#L43) | [proof](../Results/Occupancy/Generic.lean#L114) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prod_one_sub_sig_eq_inv`](../Statements/Occupancy/Generic.lean#L45) | [proof](../Results/Occupancy/Generic.lean#L117) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.Qmiss_eq_inv`](../Statements/Occupancy/Generic.lean#L49) | [proof](../Results/Occupancy/Generic.lean#L126) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.mem_allEff`](../Statements/Occupancy/Generic.lean#L54) | [proof](../Results/Occupancy/Generic.lean#L132) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.exists_injOn_dot`](../Statements/Occupancy/Generic.lean#L56) | [proof](../Results/Occupancy/Generic.lean#L137) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.effMS_eq_of_effLin_eq`](../Statements/Occupancy/Generic.lean#L59) | [proof](../Results/Occupancy/Generic.lean#L151) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.exists_class_separating`](../Statements/Occupancy/Generic.lean#L62) | [proof](../Results/Occupancy/Generic.lean#L156) | `Classical.choice`, `Quot.sound`, `propext` |

## Occupancy.Prop1

| Statement | Proof | Axioms |
|---|---|---|
| [`Occupancy.odds_ratio_eq`](../Statements/Occupancy/Prop1.lean#L16) | [proof](../Results/Occupancy/Prop1.lean#L16) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLik_congr`](../Statements/Occupancy/Prop1.lean#L23) | [proof](../Results/Occupancy/Prop1.lean#L33) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prop1_part2`](../Statements/Occupancy/Prop1.lean#L26) | [proof](../Results/Occupancy/Prop1.lean#L38) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sig_strictMono`](../Statements/Occupancy/Prop1.lean#L34) | [proof](../Results/Occupancy/Prop1.lean#L90) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.sig_injective`](../Statements/Occupancy/Prop1.lean#L36) | [proof](../Results/Occupancy/Prop1.lean#L97) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prop1_part3_mean`](../Statements/Occupancy/Prop1.lean#L38) | [proof](../Results/Occupancy/Prop1.lean#L99) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prop1_part3_counterexample`](../Statements/Occupancy/Prop1.lean#L43) | [proof](../Results/Occupancy/Prop1.lean#L107) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prop1_part3_counterexample'`](../Statements/Occupancy/Prop1.lean#L47) | [proof](../Results/Occupancy/Prop1.lean#L116) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prop1_part3_value_changes_iff`](../Statements/Occupancy/Prop1.lean#L51) | [proof](../Results/Occupancy/Prop1.lean#L128) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.prop1_part3_generic_change`](../Statements/Occupancy/Prop1.lean#L55) | [proof](../Results/Occupancy/Prop1.lean#L138) | `Classical.choice`, `Quot.sound`, `propext` |

## Occupancy.Thm1

| Statement | Proof | Axioms |
|---|---|---|
| [`Occupancy.thm1_class_counts`](../Statements/Occupancy/Thm1.lean#L13) | [proof](../Results/Occupancy/Thm1.lean#L13) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm1_part1`](../Statements/Occupancy/Thm1.lean#L18) | [proof](../Results/Occupancy/Thm1.lean#L122) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm1_part1_equal`](../Statements/Occupancy/Thm1.lean#L24) | [proof](../Results/Occupancy/Thm1.lean#L162) | `Classical.choice`, `Quot.sound`, `propext` |

## Occupancy.Thm2

| Statement | Proof | Axioms |
|---|---|---|
| [`Occupancy.map_eq_of_map_eq_of_iff`](../Statements/Occupancy/Thm2.lean#L9) | [proof](../Results/Occupancy/Thm2.lean#L9) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.C_mul_X_pow_mul_inj`](../Statements/Occupancy/Thm2.lean#L14) | [proof](../Results/Occupancy/Thm2.lean#L30) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.ParamFP.occ_α0`](../Statements/Occupancy/Thm2.lean#L36) | [proof](../Results/Occupancy/Thm2.lean#L78) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.ParamFP.occ_α`](../Statements/Occupancy/Thm2.lean#L38) | [proof](../Results/Occupancy/Thm2.lean#L79) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.ParamFP.fp_α0`](../Statements/Occupancy/Thm2.lean#L40) | [proof](../Results/Occupancy/Thm2.lean#L80) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.ParamFP.fp_α`](../Statements/Occupancy/Thm2.lean#L42) | [proof](../Results/Occupancy/Thm2.lean#L81) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLikFP_eq_sum`](../Statements/Occupancy/Thm2.lean#L60) | [proof](../Results/Occupancy/Thm2.lean#L99) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.jointSiteFP_true`](../Statements/Occupancy/Thm2.lean#L63) | [proof](../Results/Occupancy/Thm2.lean#L103) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.jointSiteFP_false`](../Statements/Occupancy/Thm2.lean#L66) | [proof](../Results/Occupancy/Thm2.lean#L107) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.eq_fp`](../Statements/Occupancy/Thm2.lean#L69) | [proof](../Results/Occupancy/Thm2.lean#L111) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.histProb_pos`](../Statements/Occupancy/Thm2.lean#L75) | [proof](../Results/Occupancy/Thm2.lean#L120) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.jointSiteFP_pos`](../Statements/Occupancy/Thm2.lean#L77) | [proof](../Results/Occupancy/Thm2.lean#L124) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLikFP_pos`](../Statements/Occupancy/Thm2.lean#L80) | [proof](../Results/Occupancy/Thm2.lean#L134) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.likFP_pos`](../Statements/Occupancy/Thm2.lean#L82) | [proof](../Results/Occupancy/Thm2.lean#L138) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.dot_eq_of_free`](../Statements/Occupancy/Thm2.lean#L86) | [proof](../Results/Occupancy/Thm2.lean#L143) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.cross_of_joint_prop`](../Statements/Occupancy/Thm2.lean#L89) | [proof](../Results/Occupancy/Thm2.lean#L151) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.exponent_identity`](../Statements/Occupancy/Thm2.lean#L94) | [proof](../Results/Occupancy/Thm2.lean#L188) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part2_free`](../Statements/Occupancy/Thm2.lean#L101) | [proof](../Results/Occupancy/Thm2.lean#L205) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part2_split`](../Statements/Occupancy/Thm2.lean#L109) | [proof](../Results/Occupancy/Thm2.lean#L245) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part2`](../Statements/Occupancy/Thm2.lean#L114) | [proof](../Results/Occupancy/Thm2.lean#L287) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part3_repairs`](../Statements/Occupancy/Thm2.lean#L118) | [proof](../Results/Occupancy/Thm2.lean#L299) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part3_constant_rates`](../Statements/Occupancy/Thm2.lean#L125) | [proof](../Results/Occupancy/Thm2.lean#L319) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part3_mono`](../Statements/Occupancy/Thm2.lean#L130) | [proof](../Results/Occupancy/Thm2.lean#L339) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.fp_neutral_imp_zfp_neutral`](../Statements/Occupancy/Thm2.lean#L136) | [proof](../Results/Occupancy/Thm2.lean#L347) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.count_keyMS`](../Statements/Occupancy/Thm2.lean#L146) | [proof](../Results/Occupancy/Thm2.lean#L362) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.keyMS_eq_iff`](../Statements/Occupancy/Thm2.lean#L149) | [proof](../Results/Occupancy/Thm2.lean#L372) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteFormula_congr`](../Statements/Occupancy/Thm2.lean#L156) | [proof](../Results/Occupancy/Thm2.lean#L388) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.likFP_eq_keyMS`](../Statements/Occupancy/Thm2.lean#L159) | [proof](../Results/Occupancy/Thm2.lean#L396) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.Qmiss_fpRef`](../Statements/Occupancy/Thm2.lean#L186) | [proof](../Results/Occupancy/Thm2.lean#L430) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.eval_expPoly_pos`](../Statements/Occupancy/Thm2.lean#L189) | [proof](../Results/Occupancy/Thm2.lean#L436) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.siteLikFP_zParam`](../Statements/Occupancy/Thm2.lean#L192) | [proof](../Results/Occupancy/Thm2.lean#L442) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.eval_site_factor`](../Statements/Occupancy/Thm2.lean#L198) | [proof](../Results/Occupancy/Thm2.lean#L469) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.log_neg_rootVal`](../Statements/Occupancy/Thm2.lean#L204) | [proof](../Results/Occupancy/Thm2.lean#L481) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_keys_of_prop`](../Statements/Occupancy/Thm2.lean#L207) | [proof](../Results/Occupancy/Thm2.lean#L490) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Occupancy.thm2_part1`](../Statements/Occupancy/Thm2.lean#L210) | [proof](../Results/Occupancy/Thm2.lean#L633) | `Classical.choice`, `Quot.sound`, `propext` |

## Simulation

| Statement | Proof | Axioms |
|---|---|---|
| [`Simulation.threshold_minimal`](../Statements/Simulation.lean#L6) | [proof](../Results/Simulation.lean#L6) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.error_seven`](../Statements/Simulation.lean#L9) | [proof](../Results/Simulation.lean#L12) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.error_positive`](../Statements/Simulation.lean#L12) | [proof](../Results/Simulation.lean#L15) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.rank_two_split`](../Statements/Simulation.lean#L15) | [proof](../Results/Simulation.lean#L18) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.endpoint`](../Statements/Simulation.lean#L18) | [proof](../Results/Simulation.lean#L23) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.grid_growth`](../Statements/Simulation.lean#L22) | [proof](../Results/Simulation.lean#L32) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.rounding`](../Statements/Simulation.lean#L27) | [proof](../Results/Simulation.lean#L39) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.stability`](../Statements/Simulation.lean#L31) | [proof](../Results/Simulation.lean#L43) | `Classical.choice`, `Quot.sound`, `propext` |
| [`Simulation.grid_obstruction`](../Statements/Simulation.lean#L35) | [proof](../Results/Simulation.lean#L47) | `Classical.choice`, `Quot.sound`, `propext` |
