module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantSetupWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantDispatch
open DeterministicSpectralRegularisation Polynomial NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram

def dispatchResult (backend : UniformBackend) (power : ℕ) (next : ℕ) (s : MachineState) : MachineState :=
 {s with pc:=address backend power next}

theorem dispatch_fetch (backend : UniformBackend) (power : ℕ) :
 (discriminantProgram backend power)[address backend power 2]?=
 some (.indexBranchLT 33109 34000 (address backend power 5) (address backend power 3)) := by
 rw [root_split backend power 2 (by decide),←beforeBlocks_length backend power 2 (by decide)]
 simpa only [block,dispatchProgram,List.singleton_append,List.append_assoc] using
   instruction_at_prefix (beforeBlocks backend power 2) (afterBlocks backend power 2)
     (.indexBranchLT 33109 34000 (address backend power 5) (address backend power 3))

theorem dispatch_moving (backend : UniformBackend) (power : ℕ) (s : MachineState)
 (hpc : s.pc=address backend power 2) (hMoving : s.indices 33109<s.indices 34000) :
 execute (discriminantProgram backend power) 1 s=some (dispatchResult backend power 5 s) := by
 have hf:=dispatch_fetch backend power
 simp [execute,step,hpc,hf,hMoving,dispatchResult]

theorem dispatch_stationary (backend : UniformBackend) (power : ℕ) (s : MachineState)
 (hpc : s.pc=address backend power 2) (hMoving : ¬s.indices 33109<s.indices 34000) :
 execute (discriminantProgram backend power) 1 s=some (dispatchResult backend power 3 s) := by
 have hf:=dispatch_fetch backend power
 simp [execute,step,hpc,hf,hMoving,dispatchResult]

/-- The actual cached GCD degree decides q=0; no zero-test witness is input. -/
theorem branch_iff_nonzero (p q : Polynomial ℂ) (hp : p.Monic) (hStrict : q.natDegree<p.natDegree)
 (s : MachineState) (hN : s.indices 34000=p.natDegree) (hD : s.indices 33109=(gcd p q).natDegree) :
 (s.indices 33109<s.indices 34000) ↔ q≠0 := by
 rw [hN,hD]
 exact (NLABrentKungPencilAlgebra.denominator_nonzero_iff_gcd_degree_lt p q hp.ne_zero hStrict).symm

end NLABrentKungDiscriminantDispatch
