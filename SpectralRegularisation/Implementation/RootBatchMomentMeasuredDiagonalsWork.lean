module

public import SpectralRegularisation.Implementation.RootBatchMomentCalibratedDiagonalsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedIntegerBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Packed

def singletonMeasuredPointer (side : Bool) : List Assignment := [
  .literal 192531 0,.add 192530 (mantissaPort side) 192531,.add 192407 187462 192531]

def measuredSingletonDiagonals (side : Bool) :=
  sequenceProgram (program (singletonMeasuredPointer side)) calibratedSingletonDiagonals

/-- The paid one-pass singleton diagonal atlas uses the observed, quantized
original Gram bank. Neither its entries nor their accuracy are supplied by
a separately computed approximate matrix. -/
theorem measured_singleton_diagonals (side : Bool) (a : MachineState) (pc : a.pc=0)
    (n d p : ℕ) (R : ℕ→ℕ→ℂ)
    (bank : IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (dimension : a.indices 187462=n-d)
    (mesh : a.registers 187464=groupMesh (momentPackingBits n p))
    (fresh : a.indices 31≤a.indices 192100) :
    ∃ t f,execute (measuredSingletonDiagonals side) t a=some f ∧
      Halted (measuredSingletonDiagonals side) f ∧ t≤25*(n-d)+10 ∧
      f.indices 31=a.indices 31 ∧
      (∀ i:Fin (n-d),‖NLAPolynomialDegree.readComplex f.memory
        (singletonDiagonalAddressFor a i.val) 0-
        ((tailMatrix d n R)ᴴ*tailMatrix d n R) i i‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹) ∧
      (∀ x,(∀ i,i<n-d → x≠singletonDiagonalAddressFor a i ∧
        x≠singletonDiagonalAddressFor a i+1) → f.memory x=a.memory x) ∧
      (∀ z,singletonDiagonalIndexPrivate (some z)=false →
        z∉[192530,192531,192407] → f.indices z=a.indices z) ∧
      (∀ z,singletonDiagonalRealPrivate (some z)=false → z≠192520 → z≠192521 →
        f.registers z=a.registers z) := by
  obtain ⟨setup,hs,_⟩:=program_correct (singletonMeasuredPointer side) a pc
  have cfg : let b:=run (singletonMeasuredPointer side) a
      b.indices 192530=a.indices (mantissaPort side) ∧ b.indices 192407=n-d := by
    cases side <;> simp [singletonMeasuredPointer,mantissaPort,run,applyAssignment,destination,value,dimension]
  have bi : ∀ z,z∉[192530,192531,192407] →
      (run (singletonMeasuredPointer side) a).indices z=a.indices z := by
    intro z outside
    simp at outside
    simp [singletonMeasuredPointer,run,applyAssignment,destination,value,Function.update_apply,
      outside.1,outside.2.1,outside.2.2]
  have bm : (run (singletonMeasuredPointer side) a).memory=a.memory:=run_memory _ _
  have br : (run (singletonMeasuredPointer side) a).registers=a.registers:=run_reals _ _
  generalize stateEq : run (singletonMeasuredPointer side) a=b at setup hs cfg bi bm br
  let c:={b with pc:=0}
  have addr (i : ℕ) : singletonDiagonalAddressFor c i=singletonDiagonalAddressFor a i := by
    simp only [singletonDiagonalAddressFor,c]
    rw [bi 192100 (by decide),bi 192104 (by decide),bi 192101 (by decide)]
  have room : c.indices 192530+2*(n-d)^2≤c.indices 192100 := by
    rw [cfg.1,bi 192100 (by decide)]
    have span:=bank.span
    nlinarith
  have grid (i : Fin (n-d)) : ‖((32*c.registers 187464:ℝ):ℂ)*
      NLAPolynomialDegree.readComplex c.memory (c.indices 192530)
        (i.val*(n-d)+i.val)-((tailMatrix d n R)ᴴ*tailMatrix d n R) i i‖≤2*((2:ℝ)^p)⁻¹ := by
    rcases bank.entries i i with ⟨r,z,read,_,_,_,_,_,_,accuracy⟩
    change ‖((32*b.registers 187464:ℝ):ℂ)*
      NLAPolynomialDegree.readComplex b.memory (b.indices 192530)
        (i.val*(n-d)+i.val)-_‖≤_
    rw [br,bm,cfg.1,read,mesh]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using accuracy
  obtain ⟨u,g,ex,hg,cost,front,values,mem,idx,re⟩:=calibrated_singleton_diagonals c rfl
    (n-d) cfg.2 room _ (((2:ℝ)^p)⁻¹) (by positivity) grid
  let f:=relocateState (program (singletonMeasuredPointer side)).length g
  refine ⟨3+1+u,f,execute_sequence _ _ _ _ _ _ _ setup hs ex,halted_sequence _ _ _ hg,
    by omega,?_,?_,?_,?_,?_⟩
  · exact front.trans (bi 31 (by decide))
  · intro i
    simpa only [f,relocateState,addr] using values i
  · intro x away
    exact (mem x (by simpa only [addr] using away)).trans (congrFun bm x)
  · intro z outside untouched
    exact (idx z outside).trans (bi z untouched)
  · intro z outside h0 h1
    exact (re z outside h0 h1).trans (congrFun br z)
#print axioms measured_singleton_diagonals
end NLARootBatch.MomentConstruction
end
