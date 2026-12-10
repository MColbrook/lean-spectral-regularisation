module

public import SpectralRegularisation.Implementation.RootBatchRawCofactorScaleWork
public import SpectralRegularisation.Implementation.RootBatchQRSignCoordinatePrepackWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAVectorRawScale NLAComplexPolynomialScale
def signScaleArgs : List Assignment:=[.literal 179040 0,.add 15 179031 179040,.mul 16 179001 179000,
  .add 132852 179001 179040,.add 132853 179000 179040,.add 132854 179031 179040]
def signScaleReals : Program:=[.copy 8 179030 1,.literal 9 0 2,.halt]
def signScalingState (a : MachineState):MachineState:=
  {a with pc:=2,registers:=Function.update (Function.update a.registers 8 (a.registers 179030)) 9 0}
def signScaleRawMatrix:=sequenceProgram (program signScaleArgs) (sequenceProgram signScaleReals scaleProgram)

theorem sign_scale_raw_matrix (a : MachineState) (pc : a.pc=0) (side : Bool) (n m b : ℕ) (z : ℕ→ℕ→ℂ)
    (nh : a.indices 179000=n) (mh : a.indices 179001=m) (sc : a.registers 179030=signMatrixScale b side)
    (input : ∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex a.memory (a.indices 179031) (i*n+j)=z i j):
    ∃ f,execute signScaleRawMatrix (18*(m*n)+17) a=some f ∧ Halted signScaleRawMatrix f ∧
      f.indices 132852=m ∧ f.indices 132853=n ∧ f.indices 132854=a.indices 179031 ∧ f.indices 31=a.indices 31 ∧
      (∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i*n+j)=signScaledMatrix b side (z i j)) ∧
      (∀ x,x<a.indices 179031 ∨ a.indices 179031+2*(m*n)≤x → f.memory x=a.memory x) ∧
      f.indices 132702=a.indices 132702 ∧ ∀ k,132700≤k → f.registers k=a.registers k:=by
  obtain ⟨go,hp,_⟩:=NLANaturalIndexCode.program_correct signScaleArgs a pc
  let c:={run signScaleArgs a with pc:=0}
  have ex : execute signScaleReals 2 c=some (signScalingState c):=by simp [signScaleReals,signScalingState,step,execute,c]
  have hh : Halted signScaleReals (signScalingState c):=rfl
  let g:={signScalingState c with pc:=0}
  have cfg : g.indices 15=a.indices 179031 ∧ g.indices 16=m*n ∧ g.indices 132852=m ∧ g.indices 132853=n ∧
      g.indices 132854=a.indices 179031 ∧ g.indices 31=a.indices 31 ∧ g.indices 132702=a.indices 132702:=by
    simp [g,c,signScalingState,signScaleArgs,run,applyAssignment,destination,value,nh,mh]
  obtain ⟨base,count,hgt,wid,ptr,front,kb⟩:=cfg
  have mag : NLAPolynomialDegree.leadingValue g=(signMatrixScale b side:ℂ):=by
    apply Complex.ext <;> simp [g,c,signScalingState,signScaleArgs,run,applyAssignment,NLAPolynomialDegree.leadingValue,sc]
  have pos : (signMatrixScale b side:ℂ)≠0:=by exact_mod_cast (sign_matrix_scale_pos b side).ne'
  have mem : g.memory=a.memory:=run_memory _ _
  obtain ⟨f,run,stop,_,res⟩:=NLAVectorRawScale.scaleProgram_correct _ _ _ g rfl base count mag (Or.inr pos)
  have mid:=execute_sequence _ _ _ _ _ _ _ ex hh run
  have both:=execute_sequence _ _ _ _ _ _ _ go hp mid
  have clock : signScaleArgs.length+1+(2+1+(18*(m*n)+7))=18*(m*n)+17:=by change 6+1+_=_;omega
  rw [clock] at both
  have pp : f.indices 132854=a.indices 179031:=(res.indices _ (by decide)).trans ptr
  refine ⟨_,both,halted_sequence _ _ _ (halted_sequence _ _ _ stop),(res.indices _ (by decide)).trans hgt,
    (res.indices _ (by decide)).trans wid,pp,(res.indices _ (by decide)).trans front,?_,?_,(res.indices _ (by decide)).trans kb,?_⟩
  · intro i hi j hj;change NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i*n+j)=_
    have lim : (i+1)*n≤m*n:=Nat.mul_le_mul_right n hi
    rw [Nat.add_mul,Nat.one_mul] at lim
    rw [pp,res.words _ (by omega),mem,input i hi j hj];rfl
  · intro x hx;exact (res.memory x hx).trans (congrFun mem x)
  · intro k hk;apply (res.registers k (by omega)).trans
    simp only [g,c,signScalingState,Function.update_of_ne (show k≠8 by omega),Function.update_of_ne (show k≠9 by omega)]
    exact congrFun (run_reals signScaleArgs a) k
end NLARootBatch.Packed
end
