module

public import SpectralRegularisation.Implementation.RootTerminalGatherWork
public import SpectralRegularisation.Implementation.RootTerminalConjugateScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNominal
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def vectorProgram : Program := sequenceProgram gatherProgram (sequenceProgram conjStage divStage)

theorem vector_correct (s : MachineState) (pc : s.pc=0) (safe : 0<s.registers 129001)
    (width : 1≤s.indices 129004)
    (sg : s.indices 129001+s.indices 129000*(2*s.indices 129004)≤s.indices 129002)
    (sc : s.indices 129002+2*s.indices 129000≤s.indices 129003) :
    let n:=s.indices 129000
    let src:=s.indices 129001
    let tmp:=s.indices 129002
    let out:=s.indices 129003
    let stride:=s.indices 129004
    let c:=s.registers 129001
    ∃ t f,execute vectorProgram t s=some f ∧ Halted vectorProgram f ∧ t≤83*n+57 ∧
      (∀ j,j<n → NLAPolynomialDegree.readComplex f.memory out j =
        star (NLAPolynomialDegree.readComplex s.memory src (j*stride))/((2*c:ℝ):ℂ)) ∧
      (∀ k,(k<tmp ∨ tmp+2*n≤k) → (k<out ∨ out+2*n≤k) → f.memory k=s.memory k) ∧
      (∀ k,129000≤k → f.indices k=s.indices k) ∧ (∀ k,129000≤k → f.registers k=s.registers k) := by
  intro n src tmp out stride c
  obtain ⟨g,a,eg,hg,gc,gw,gm,gi,gr⟩:=gather_correct s pc width sg
  let u:={a with pc:=0}
  have cnt : u.indices 129000=n:=gi _ (by decide)
  have stat : u.indices 129002=tmp:=gi _ (by decide)
  have dst : u.indices 129003=out:=gi _ (by decide)
  have ec : u.indices 129002+2*u.indices 129000≤u.indices 129003 :=by rwa [cnt,stat,dst]
  obtain ⟨h,b,eb,hb,hc,bw,bm,bi,br⟩:=conj_correct u rfl ec
  let v:={b with pc:=0}
  have cnt' : v.indices 129000=n:=(bi _ (by decide)).trans cnt
  have dst' : v.indices 129003=out:=(bi _ (by decide)).trans dst
  have cc : v.registers 129001=c:=(br _ (by decide)).trans (gr _ (by decide))
  have saf : 0<v.registers 129001 :=cc ▸ safe
  obtain ⟨z,ez,hz,zw,zm,zi,zr⟩:=div_correct v rfl saf
  have run:=execute_sequence _ _ _ _ _ _ _ eb hb ez
  have halt:=halted_sequence conjStage divStage _ hz
  rw [cnt] at hc
  refine ⟨g+1+(h+1+(18*v.indices 129000+13)),_,execute_sequence _ _ _ _ _ _ _ eg hg run,
    halted_sequence _ _ _ halt,by rw [cnt'];omega,?_,?_,?_,?_⟩
  · intro j hj
    have w:=zw j (cnt' ▸ hj)
    rw [dst',cc] at w
    have w':=bw j (cnt ▸ hj)
    rw [stat,dst] at w'
    change NLAPolynomialDegree.readComplex z.memory out j=_
    rw [w]
    change NLAPolynomialDegree.readComplex b.memory out j/_=_
    rw [w']
    exact congrArg (fun z:ℂ=>star z/((2*c:ℝ):ℂ)) (gw j hj)
  · intro k ht ho
    have du : k<v.indices 129003 ∨ v.indices 129003+2*v.indices 129000≤k := by simpa only [dst',cnt'] using ho
    have bu : k<u.indices 129003 ∨ u.indices 129003+2*u.indices 129000≤k := by simpa only [dst,cnt] using ho
    exact (zm k du).trans ((bm k bu).trans (gm k ht))
  · intro k hk
    exact (zi k hk).trans ((bi k hk).trans (gi k hk))
  · intro k hk
    exact (zr k hk).trans ((br k hk).trans (gr k hk))
end NLARootTerminalNominal
end
