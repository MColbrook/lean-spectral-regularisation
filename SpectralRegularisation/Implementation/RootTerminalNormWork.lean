module

public import SpectralRegularisation.Implementation.RootTerminalScanWork
public import SpectralRegularisation.Implementation.RootDyadicNormRootWork

@[expose] public section

/-! Three guarded Babylonian refinements turn the existing computed
dyadic upper norm estimate into the factor 1.01 used by the paper. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNorm
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def refineNorm (x d : ℝ) : ℝ := (d+x/d)/2

theorem error_bound {a d e : ℝ} (ha : 0<a) (hd : a≤d) (_he : 0≤e) (de : d-a≤e*a) :
    a≤refineNorm (a^2) d ∧ refineNorm (a^2) d-a≤(e^2/2)*a := by
  have dp:=ha.trans_le hd
  have eq : refineNorm (a^2) d-a=(d-a)^2/(2*d) := by
    unfold refineNorm
    field_simp
    ring
  have ds := pow_le_pow_left₀ (sub_nonneg.mpr hd) de 2
  have dn:=mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg e) ha.le)
  constructor
  · have hz : 0≤refineNorm (a^2) d-a := by rw [eq];positivity
    linarith
  · rw [eq]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [ds,dn]

theorem three_estimates {a d : ℝ} (ha : 0<a) (hd : a≤d) (hd' : d≤2*a) :
    let d1:=refineNorm (a^2) d
    let d2:=refineNorm (a^2) d1
    let d3:=refineNorm (a^2) d2
    a≤d1 ∧ a≤d2 ∧ a≤d3 ∧ d3≤(101/100)*a := by
  intro d1 d2 d3
  have one:=error_bound (e:=1) ha hd (by norm_num) (by linarith)
  have d1b : d1-a≤(1/2)*a := by simpa only [one_pow] using one.2
  have two:=error_bound ha one.1 (by norm_num : (0:ℝ)≤1/2) d1b
  have d2b : d2-a≤(1/8)*a := by convert two.2 using 1; norm_num
  have three:=error_bound ha two.1 (by norm_num : (0:ℝ)≤1/8) d2b
  refine ⟨one.1,two.1,three.1,?_⟩
  change refineNorm (a^2) (refineNorm (a^2) (refineNorm (a^2) d))≤(101/100)*a
  linarith [three.2]

def stepProgram : Program := [
  .literal 2 (1/2) 1,.div 3 0 1 2,.add 1 1 3 3,.mul 1 1 2 4,.halt]

def stepped (s : MachineState) : MachineState :=
  {s with
    pc:=4
    registers:=Function.update
      (Function.update (Function.update s.registers 2 (1/2)) 3 (s.registers 0/s.registers 1))
      1 (refineNorm (s.registers 0) (s.registers 1))}

theorem step_executes (s : MachineState) (pc : s.pc=0) (safe : 0<s.registers 1) :
    execute stepProgram 4 s=some (stepped s) ∧ Halted stepProgram (stepped s) := by
  refine ⟨?_,rfl⟩
  simp [stepProgram,execute,step,pc,stepped,refineNorm,safe.ne',div_eq_mul_inv]

def triple : Program := sequenceProgram stepProgram (sequenceProgram stepProgram stepProgram)
def program : Program := sequenceProgram NLARootDyadicNormEstimate.normProgram triple

theorem program_correct (b : ℕ) (s : MachineState) (pc : s.pc=0) (pos : 0<s.registers 0)
    (hi : s.registers 0≤(4:ℝ)^b) (lo : 1≤(4:ℝ)^b*s.registers 0) :
    ∃ t f,execute program t s=some f ∧ Halted program f ∧ t≤8*b+24 ∧
      Real.sqrt (s.registers 0)≤f.registers 1 ∧ f.registers 1≤(101/100)*Real.sqrt (s.registers 0) ∧
      f.registers 0=s.registers 0 ∧ f.memory=s.memory ∧ f.indices=s.indices ∧
      ∀ k,8≤k → f.registers k=s.registers k := by
  obtain ⟨q,v,qrun,qhalt,_,qc,dy⟩:=NLARootDyadicNormEstimate.normProgram_correct b s pc pos hi lo
  let a:=Real.sqrt (s.registers 0)
  let d:=v.registers 1
  have ap : 0<a:=Real.sqrt_pos.mpr pos
  have asq : a^2=s.registers 0:=Real.sq_sqrt pos.le
  have lb : a≤d := (sq_le_sq₀ ap.le dy.scale_positive.le).mp (asq.trans_le (dy.bounds.1.trans_eq dy.square))
  have ub : d≤2*a := by
    apply (sq_le_sq₀ dy.scale_positive.le (by positivity)).mp
    rw [mul_pow,asq]
    nlinarith only [dy.bounds.2,dy.square]
  have acc:=three_estimates ap lb ub
  let s1:={v with pc:=0}
  let r1:=stepped s1
  let s2:={r1 with pc:=0}
  let r2:=stepped s2
  let s3:={r2 with pc:=0}
  let r3:=stepped s3
  have rw0 : v.registers 0=a^2:=dy.input_preserved.trans asq.symm
  have h1 : r1.registers 1=refineNorm (a^2) d := by simp [r1,stepped,s1,rw0,d]
  have h2 : r2.registers 1=refineNorm (a^2) (refineNorm (a^2) d) := by
    change refineNorm (r1.registers 0) (r1.registers 1)=_
    rw [h1]
    change refineNorm (v.registers 0) _=_
    rw [rw0]
  have h3 : r3.registers 1=refineNorm (a^2) (refineNorm (a^2) (refineNorm (a^2) d)) := by
    change refineNorm (r2.registers 0) (r2.registers 1)=_
    rw [h2]
    change refineNorm (v.registers 0) _=_
    rw [rw0]
  have a1:=step_executes s1 rfl dy.scale_positive
  have a2:=step_executes s2 rfl (show 0<r1.registers 1 by rw [h1];exact ap.trans_le acc.1)
  have a3:=step_executes s3 rfl (show 0<r2.registers 1 by rw [h2];exact ap.trans_le acc.2.1)
  have end2:=execute_sequence _ _ _ _ _ _ _ a2.1 a2.2 a3.1
  have endH:=halted_sequence stepProgram stepProgram _ a3.2
  have end1:=execute_sequence _ _ _ _ _ _ _ a1.1 a1.2 end2
  have endH':=halted_sequence stepProgram (sequenceProgram stepProgram stepProgram) _ endH
  refine ⟨q+1+(4+1+(4+1+4)),_,execute_sequence _ _ _ _ _ _ _ qrun qhalt end1,
    halted_sequence _ _ _ endH',by omega,?_,?_,dy.input_preserved,dy.memory_preserved,dy.indices_preserved,?_⟩
  · change a≤r3.registers 1
    rw [h3];exact acc.2.2.1
  · change r3.registers 1≤(101/100)*a
    rw [h3];exact acc.2.2.2
  · intro k hk
    change r3.registers k=s.registers k
    simpa [r3,s3,r2,s2,r1,s1,stepped,Function.update_of_ne (by omega : k≠1),
      Function.update_of_ne (by omega : k≠2),Function.update_of_ne (by omega : k≠3)] using dy.real_frame k hk

end NLARootTerminalNorm
end
