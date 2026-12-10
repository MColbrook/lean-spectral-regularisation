module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonBetaAdvanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.MomentGeometry NLARootBatch.Packed
/-- The full per-coarse-window singleton/Taylor atlas producer. Each cached
feature column is visited once and all measured product rows are retained. -/
theorem write_all_singleton_products {k q : ℕ} (xs : List (Fin k)) (a : MachineState) (pc : a.pc=0)
    (injective : Function.Injective (fun i : Fin xs.length=>xs[i.val].val))
    (positive : 0<a.indices 192101) (count : a.indices 192403=xs.length) (width : a.indices 192408=q)
    (columns : singletonCoarseFeatureBase a+q≤a.indices 192101)
    (words : StoredOrdinals xs (a.indices 190480) a.memory)
    (listRoom : a.indices 190480+xs.length≤a.indices 192100)
    (products : ∀ beta,beta<q → singletonBetaProductBase a beta+2*xs.length≤a.indices 192100) :
    ∃ t f,execute allSingletonProducts t a=some f ∧ Halted allSingletonProducts f ∧
      t≤q*(xs.length*(58+11*Nat.clog 2 (k+1))+8)+3 ∧ SingletonBetaPrefix xs a q f ∧
      f.indices 31=a.indices 31 := by
  let g:=run zeroSingletonBeta a
  let I:=SingletonBetaPrefix xs a
  obtain ⟨zero,hg,_⟩:=program_correct zeroSingletonBeta a pc
  have idx (z : ℕ) (outside : z≠192405) : g.indices z=a.indices z := by
    simp [g,zeroSingletonBeta,run,applyAssignment,destination,value,Function.update_apply,outside]
  have init : I 0 g := by
    constructor
    · simp [g,zeroSingletonBeta,run,applyAssignment,destination,value]
    · intro z outside
      apply idx
      intro bad
      subst z
      have same : singletonBetaIndexPrivate (some 192405)=true:=by decide +kernel
      rw [same] at outside
      contradiction
    · intro z _;exact congrFun (run_reals zeroSingletonBeta a) z
    · intro beta impossible;omega
    · intro x _;exact congrFun (run_memory zeroSingletonBeta a) x
  have step (b : ℕ) (s : MachineState) (less : b<q) (hist : I b s)
      (_cur : s.indices 192405=b) (_lim : s.indices 192408=q) :
      ∃ t f,execute singletonBetaStep t {s with pc:=0}=some f ∧ Halted singletonBetaStep f ∧
        t≤xs.length*(58+11*Nat.clog 2 (k+1))+6 ∧ I (b+1) f ∧
        f.indices 192405=b+1 ∧ f.indices 192408=q := by
    obtain ⟨t,f,ex,hf,cost,next⟩:=advance_singleton_beta hist less injective positive count columns words listRoom products
    exact ⟨t,f,ex,hf,cost,next,next.count,(next.indices 192408 (by decide +kernel)).trans width⟩
  obtain ⟨t,f,ex,hf,cost,last,_,_⟩:=scan_by_local_price 192405 192408 q singletonBetaStep I
    (fun _=>xs.length*(58+11*Nat.clog 2 (k+1))+6) step g init init.count ((idx 192408 (by decide)).trans width)
  let out:=relocateState (program zeroSingletonBeta).length {f with pc:=Scan.finish singletonBetaStep}
  have final : I q out:=⟨last.count,last.indices,last.registers,last.done,last.unchanged⟩
  refine ⟨1+1+t,out,execute_sequence _ _ _ _ _ _ _ zero hg ex,halted_sequence _ _ _ hf,?_,
    final,final.indices 31 (by decide +kernel)⟩
  have bound : t≤q*(xs.length*(58+11*Nat.clog 2 (k+1))+6+2)+1 := by simpa using cost
  have fee : xs.length*(58+11*Nat.clog 2 (k+1))+6+2=xs.length*(58+11*Nat.clog 2 (k+1))+8 := by omega
  rw [fee] at bound
  omega
#print axioms write_all_singleton_products
end NLARootBatch.MomentConstruction
end
