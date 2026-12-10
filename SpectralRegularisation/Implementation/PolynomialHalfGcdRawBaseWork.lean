module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdBaseTraceWork

@[expose] public section

/-! Raw ordinary-input base cases of the same fixed recursive program.
All degree/leading words and the branch choice are computed by its node scan.
The end point is child completion, before testing the parent stack cursor. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdRawBase
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdBase NLAPolynomialHalfGcdBaseTrace
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram leafProgram

theorem raw_base_to_completed (k N M : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (hBase : g = 0 ∨ f.natDegree = 0)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    let out := initial.indices 1600+initial.indices 1601
    let T := if g = 0 then identity else step (f/g)
    ∃ ticks final, execute (rootProgram k) ticks initial = some final ∧ final.pc = address k 5 ∧
      (rootProgram k)[final.pc]? = some (.indexLiteral 1550 0 (address k 5+1)) ∧
      final.indices 1608 = initial.indices 1601 ∧ final.indices 1609 = 1 ∧
      final.indices 1601 = initial.indices 1601+8 ∧
      final.indices 1620 = (if g = 0 then f.natDegree else 0) ∧
      final.indices 1621 = (if g = 0 then 0 else 1) ∧
      word final 48 49 = 1 ∧ word final 50 51 = (if g = 0 then f.leadingCoeff else g.leadingCoeff) ∧
      word final 52 53 = (if g = 0 then 1 else -1) ∧ TransformWords final.memory out 1 T ∧
      (∀ x, x < out ∨ out+8 ≤ x → final.memory x = initial.memory x) ∧
      final.indices 1590 = initial.indices 1590 ∧ final.indices 1600 = initial.indices 1600 ∧
      final.indices 1605 = initial.indices 1605 ∧
      (∀ i, 1630 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 12*(N+M)+280 := by
  classical
  dsimp only
  let constant : Bool := if g = 0 then false else true
  let T : Transform ℂ := if g = 0 then identity else step (f/g)
  obtain ⟨ts,vs,es,ss,pcS,nS,mS,nBound,mBound,orderS,fPointer,gPointer,workS,degreeS,clearS,
    weightS,leadingS,unusedS,leadingGS,memS,metaS,regS,costS⟩ :=
    NLAPolynomialHalfGcdNodeStart.startProgram_correct N M f g hf hg hNonzero hOrder initial hpc hN hM hFWords hGWords
  let scanned := callResult k 0 1 vs
  have sourceState : {initial with pc := 0} = initial := by rw [←hpc]
  have first := execute_call k 0 1 NLAPolynomialHalfGcdNodeStart.startProgram (by decide) rfl
    initial vs (by simpa [address] using hpc) ts (by simpa only [sourceState] using es) ss
  obtain ⟨tg,guardTrace,costG⟩ := initial_guard_execute k scanned rfl
  let decided := guarded k scanned
  have indexD (i : ℕ) (h0 : i ≠ 1550) (h1 : i ≠ 1551) : decided.indices i = vs.indices i := by
    simp only [decided,guarded,scanned,callResult,relocateState,Function.update_of_ne h0,Function.update_of_ne h1]
  have oldD (i : ℕ) (hi : 1531 ≤ i) (h0 : i ≠ 1550) (h1 : i ≠ 1551) :
      decided.indices i = initial.indices i := (indexD i h0 h1).trans (metaS i hi h0 h1)
  have arenaD := oldD 1600 (by decide) (by decide) (by decide)
  have frontierD := oldD 1601 (by decide) (by decide) (by decide)
  have degreeD : decided.indices 1510 = f.natDegree := (indexD 1510 (by decide) (by decide)).trans degreeS
  have decidedMemory : decided.memory = initial.memory := memS
  have decidedWeight : word decided 32 33 = 1 := weightS
  have decidedF : word decided 34 35 = f.leadingCoeff := leadingS
  have decidedG : word decided 38 39 = g.leadingCoeff := leadingGS
  have targetD : decided.pc = address k (if constant then 3 else 2) := by
    by_cases hzero : g = 0
    · simp [decided,guarded,scanned,callResult,relocateState,mS,constant,hzero]
    · have hfn : f.natDegree = 0 := hBase.resolve_left hzero
      simp [decided,guarded,scanned,callResult,relocateState,mS,nS,constant,hzero,hfn]
  have hBeta : constant = true → word decided 38 39 ≠ 0 := by
    intro hc
    have hzero : g ≠ 0 := by intro h;simp [constant,h] at hc
    rw [decidedG]
    exact leadingCoeff_ne_zero.mpr hzero
  obtain ⟨tl,vl,el,pcL,fetchL,matrixL,countL,frontL,degreeL,parityL,weightL,leadingL,detL,wordsL,memL,metaL,regL,costL⟩ :=
    leaf_to_completed k constant decided targetD hBeta
  have transformD : leafTransform constant decided = T := by
    by_cases hzero : g = 0
    · simp [leafTransform,T,constant,hzero]
    · have hfn : f.natDegree = 0 := hBase.resolve_left hzero
      have hgn : g.natDegree = 0 := by omega
      have constantLeading (p : Polynomial ℂ) (hp : p.natDegree = 0) : p = C p.leadingCoeff := by
        have hc : p.coeff 0 = p.leadingCoeff := by simpa [hp] using (coeff_natDegree (p := p))
        exact (NLAPolynomialResultantEuclid.constant_of_natDegree_zero p hp).trans (congrArg C hc)
      have quotient : f/g = C (f.leadingCoeff/g.leadingCoeff) := by
        calc
          f/g = (C f.leadingCoeff)/(C g.leadingCoeff) :=
            congrArg₂ (fun a b : Polynomial ℂ => a/b) (constantLeading f hfn) (constantLeading g hgn)
          _ = C (f.leadingCoeff/g.leadingCoeff) := by rw [←C_div]
      simp only [leafTransform,constant,hzero,ite_false,ite_true,T,decidedF,decidedG]
      rw [quotient]
  have left := NLAScalarTrialSelector.execute_trans (rootProgram k) (ts+1) tg initial scanned decided first guardTrace
  have whole := NLAScalarTrialSelector.execute_trans (rootProgram k) (ts+1+tg) tl initial decided vl left el
  have finalFrame (i : ℕ) (hi : 1531 ≤ i) (h0 : i ≠ 1550) (h1 : i ≠ 1551) (h2 : i ≠ 1552)
      (hF : i ≠ 1601) (hM : i ≠ 1608) (hC : i ≠ 1609) (hD : i ≠ 1620) (hP : i ≠ 1621) :
      vl.indices i = initial.indices i :=
    (metaL i (by omega) (by omega) (by omega) h0 h1 h2 hF hM hC hD hP).trans (oldD i hi h0 h1)
  refine ⟨ts+1+tg+tl,vl,whole,pcL,fetchL,matrixL.trans frontierD,countL,
    frontL.trans (congrArg (·+8) frontierD),?_,?_,weightL.trans decidedWeight,?_,?_,?_,?_,
    finalFrame 1590 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    finalFrame 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    finalFrame 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_,?_,?_⟩
  · rw [degreeD] at degreeL
    simpa [constant] using degreeL
  · simpa [constant] using parityL
  · rw [decidedF,decidedG] at leadingL
    simpa [constant] using leadingL
  · simpa [constant] using detL
  · rw [arenaD,frontierD,transformD] at wordsL
    exact wordsL
  · intro x hx
    exact (memL x (by simpa only [arenaD,frontierD] using hx)).trans (congrFun decidedMemory x)
  · intro i hi
    exact finalFrame i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    exact (regL i hi).trans (regS i (by omega))
  · have hMax : (if constant then 197 else 52) ≤ (197:ℕ) := by split <;> omega
    have hCost : tl ≤ 197 := costL.trans hMax
    omega

end NLAPolynomialHalfGcdRawBase
end
