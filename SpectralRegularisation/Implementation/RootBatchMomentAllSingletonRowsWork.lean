module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonRowAdvanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.MomentGeometry NLARootBatch.Packed
def zeroSingletonRow : List Assignment := [.literal 192500 0]
def allSingletonRows := sequenceProgram (program zeroSingletonRow)
  (Scan.code 192500 192403 singletonMomentRowStep)
/-- All actual neighborhood rows for one cached coarse-feature product.
The time is linear in the neighborhood size, including the paid label reads. -/
theorem write_all_singleton_rows {k : ℕ} (xs : List (Fin k)) (a : MachineState) (pc : a.pc=0)
    (injective : Function.Injective (fun i : Fin xs.length=>xs[i.val].val))
    (positive : 0<a.indices 192101) (count : a.indices 192403=xs.length)
    (words : StoredOrdinals xs (a.indices 190480) a.memory)
    (listRoom : a.indices 190480+xs.length≤a.indices 192100)
    (productRoom : coarseMomentProductBase a+2*xs.length≤a.indices 192100) :
    ∃ t f,execute allSingletonRows t a=some f ∧ Halted allSingletonRows f ∧
      t≤xs.length*(58+11*Nat.clog 2 (k+1))+3 ∧ SingletonRowsPrefix xs a xs.length f := by
  let g:=run zeroSingletonRow a
  let I:=SingletonRowsPrefix xs a
  obtain ⟨zero,hg,_⟩:=program_correct zeroSingletonRow a pc
  have idx (z : ℕ) (outside : z≠192500) : g.indices z=a.indices z := by
    simp [g,zeroSingletonRow,run,applyAssignment,destination,value,Function.update_apply,outside]
  have init : I 0 g := by
    constructor
    · simp [g,zeroSingletonRow,run,applyAssignment,destination,value]
    · intro z outside
      apply idx
      intro bad
      subst z
      have same : singletonRowIndexPrivate (some 192500)=true:=by decide +kernel
      rw [same] at outside
      contradiction
    · intro z _;exact congrFun (run_reals zeroSingletonRow a) z
    · intro i impossible;omega
    · intro x _;exact congrFun (run_memory zeroSingletonRow a) x
  have step (j : ℕ) (s : MachineState) (less : j<xs.length) (hist : I j s)
      (_cur : s.indices 192500=j) (_lim : s.indices 192403=xs.length) :
      ∃ t f,execute singletonMomentRowStep t {s with pc:=0}=some f ∧ Halted singletonMomentRowStep f ∧
        t≤56+11*Nat.clog 2 (k+1) ∧ I (j+1) f ∧ f.indices 192500=j+1 ∧ f.indices 192403=xs.length := by
    obtain ⟨t,f,ex,hf,cost,next⟩:=advance_singleton_rows hist less injective positive words listRoom productRoom
    exact ⟨t,f,ex,hf,cost,next,next.count,(next.indices 192403 (by decide +kernel)).trans count⟩
  obtain ⟨t,f,ex,hf,cost,last,_,_⟩:=scan_by_local_price 192500 192403 xs.length singletonMomentRowStep I
    (fun _=>56+11*Nat.clog 2 (k+1)) step g init init.count ((idx 192403 (by decide)).trans count)
  let out:=relocateState (program zeroSingletonRow).length {f with pc:=Scan.finish singletonMomentRowStep}
  have final : I xs.length out:=⟨last.count,last.indices,last.registers,last.done,last.unchanged⟩
  refine ⟨1+1+t,out,execute_sequence _ _ _ _ _ _ _ zero hg ex,halted_sequence _ _ _ hf,?_,final⟩
  have bound : t≤xs.length*(56+11*Nat.clog 2 (k+1)+2)+1 := by simpa using cost
  have fee : 56+11*Nat.clog 2 (k+1)+2=58+11*Nat.clog 2 (k+1) := by omega
  rw [fee] at bound
  omega
#print axioms write_all_singleton_rows
end NLARootBatch.MomentConstruction
end
