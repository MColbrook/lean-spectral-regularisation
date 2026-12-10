module

public import SpectralRegularisation.Implementation.BrentKungModularProductProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularProductSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungModularProductProgram Polynomial

theorem setup_execution (k b next : ℕ) (args : List Assignment) (hb : b < 6)
    (hBlock : block k b=call k b next (program args)) (s : MachineState)
    (hpc : s.pc=address k b) :
    execute (modularProductProgram k) (args.length+1) s=some (prepared k b next args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
  exact execute_call k b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (k b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared k b next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (k b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared k b next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_pc (k b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared k b next args s).pc=address k next := rfl

theorem prepared_index (k b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared k b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc := 0} r hOut

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem product_values (k : ℕ) (s : MachineState) :
    (run (productAssignments k) s).indices 0=s.indices 2500 ∧
    (run (productAssignments k) s).indices 1=s.indices 2500 ∧
    (run (productAssignments k) s).indices 15=s.indices 2501 ∧
    (run (productAssignments k) s).indices 16=s.indices 2502 ∧
    (run (productAssignments k) s).indices 17=s.indices 2505 ∧
    (run (productAssignments k) s).indices 18=s.indices 2505+4*s.indices 2500 ∧
    (run (productAssignments k) s).indices 2524=productCount (s.indices 2500) ∧
    (run (productAssignments k) s).indices 2525=s.indices 2500+1 ∧
    (run (productAssignments k) s).indices 2530=divisionBase k (s.indices 2500) (s.indices 2505) ∧
    (run (productAssignments k) s).indices 2540=workspaceEnd k (s.indices 2500) (s.indices 2505) := by
  simp [productAssignments,run,applyAssignment,value,destination,productCount,divisionBase,workspaceEnd,
    NLAToomRootExecution.scratchWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem remainder_values (s : MachineState) :
    (run remainderAssignments s).indices 2300=s.indices 2524 ∧
    (run remainderAssignments s).indices 2301=s.indices 2525 ∧
    (run remainderAssignments s).indices 2302=s.indices 2505 ∧
    (run remainderAssignments s).indices 2303=s.indices 2503 ∧
    (run remainderAssignments s).indices 2304=s.indices 2530 ∧
    (run remainderAssignments s).indices 2305=s.indices 2500 ∧
    (run remainderAssignments s).indices 2306=s.indices 2504 := by
  simp [remainderAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
    (run returnAssignments s).indices 0=s.indices 2500 ∧
    (run returnAssignments s).indices 16=s.indices 2504 := by
  simp [returnAssignments,run,applyAssignment,value,destination]

theorem product_support (e : ℕ) (p q : Polynomial ℂ)
    (hp : p.degree < (e : WithBot ℕ)) (hq : q.degree < (e : WithBot ℕ)) :
    (p*q).degree < (productCount e : WithBot ℕ) := by
  by_cases hP : p=0
  · simp [hP]
  by_cases hQ : q=0
  · simp [hQ]
  have hPN : p.natDegree < e := by rw [degree_eq_natDegree hP] at hp;exact_mod_cast hp
  have hQN : q.natDegree < e := by rw [degree_eq_natDegree hQ] at hq;exact_mod_cast hq
  rw [degree_eq_natDegree (mul_ne_zero hP hQ),natDegree_mul hP hQ]
  exact_mod_cast (show p.natDegree+q.natDegree < productCount e by unfold productCount;omega)

theorem divisionBase_ge (k e B : ℕ) : B ≤ divisionBase k e B := by
  unfold divisionBase
  omega

theorem remainder_workspace_le (k e B : ℕ) (he : 0 < e) :
    NLAPolynomialRemainderNodeCalls.workspaceEnd k (productCount e) (divisionBase k e B) e ≤
      workspaceEnd k e B := by
  have hBound := NLAPolynomialRemainderNodeBounds.workspaceEnd_le k (productCount e)
    (divisionBase k e B) e (e+1) (2*e)
      (by unfold productCount;omega) (by omega) (by omega)
  calc
    _ ≤ divisionBase k e B+(134*k+24)*(2*e) := hBound
    _ = workspaceEnd k e B := by
      unfold divisionBase workspaceEnd NLAToomRootExecution.scratchWords
      ring

end NLABrentKungModularProductSetup
