module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonDiagonalAdvanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
theorem write_all_singleton_diagonals (a : MachineState) (pc : a.pc=0) (k : ℕ)
    (dimension : a.indices 192407=k) (room : a.indices 192530+2*k^2≤a.indices 192100) :
    ∃ t f,execute allSingletonDiagonals t a=some f ∧ Halted allSingletonDiagonals f ∧
      t≤25*k+3 ∧ SingletonDiagonalPrefix a k k f ∧ f.indices 31=a.indices 31 := by
  let g:=run zeroSingletonDiagonal a
  let I:=SingletonDiagonalPrefix a k
  obtain ⟨zero,hg,_⟩:=program_correct zeroSingletonDiagonal a pc
  have idx (z : ℕ) (outside : z≠192501) : g.indices z=a.indices z := by
    simp [g,zeroSingletonDiagonal,run,applyAssignment,destination,value,Function.update_apply,outside]
  have init : I 0 g := by
    constructor
    · simp [g,zeroSingletonDiagonal,run,applyAssignment,destination,value]
    · intro z outside
      apply idx
      intro bad;subst z
      have same : singletonDiagonalIndexPrivate (some 192501)=true:=by decide +kernel
      rw [same] at outside
      contradiction
    · intro z _;exact congrFun (run_reals zeroSingletonDiagonal a) z
    · intro i impossible;omega
    · intro x _;exact congrFun (run_memory zeroSingletonDiagonal a) x
  have step (j : ℕ) (s : MachineState) (less : j<k) (hist : I j s)
      (_cur : s.indices 192501=j) (_lim : s.indices 192407=k) :
      ∃ t f,execute singletonDiagonalStep t {s with pc:=0}=some f ∧ Halted singletonDiagonalStep f ∧
        t≤23 ∧ I (j+1) f ∧ f.indices 192501=j+1 ∧ f.indices 192407=k := by
    obtain ⟨f,ex,hf,next⟩:=advance_singleton_diagonal hist less dimension room
    exact ⟨23,f,ex,hf,le_rfl,next,next.count,(next.indices 192407 (by decide +kernel)).trans dimension⟩
  obtain ⟨t,f,ex,hf,cost,last,_,_⟩:=scan_by_local_price 192501 192407 k singletonDiagonalStep I
    (fun _=>23) step g init init.count ((idx 192407 (by decide)).trans dimension)
  let out:=relocateState (program zeroSingletonDiagonal).length {f with pc:=Scan.finish singletonDiagonalStep}
  have final : I k out:=⟨last.count,last.indices,last.registers,last.done,last.unchanged⟩
  refine ⟨1+1+t,out,execute_sequence _ _ _ _ _ _ _ zero hg ex,halted_sequence _ _ _ hf,?_,
    final,final.indices 31 (by decide +kernel)⟩
  have bound : t≤k*25+1 := by simpa using cost
  omega
#print axioms write_all_singleton_diagonals
end NLARootBatch.MomentConstruction
end
