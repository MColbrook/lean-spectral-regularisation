module

/- Attributed source port of PolynomialRemainderPairCallsWork; original pinned source SHA256 df6fc66ef9a3392325e8e0f20ba1d2d303379111cbf3066e32d428fe1763e650. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderPairProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderPairCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAFFTClientPolynomialRemainderPairProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

def workspaceEnd (k R W : ℕ) : ℕ := W+(134*k+24)*(2*R+1)

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b < 5)
    (hBlock : block k b = call k b next (program assignments)) (s : MachineState)
    (hpc : s.pc = address k b) :
    execute (pairProgram k) (assignments.length+1) s = some (prepared k b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call k b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).memory = s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem setup_registers (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).registers = s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem setup_index (k b next r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hOut : ∀ a ∈ assignments, r ≠ destination a) :
    (prepared k b next assignments s).indices r = s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside assignments {s with pc := 0} r hOut

theorem first_values (s : MachineState) :
    (run firstAssignments s).indices 2300 = 2*s.indices 2400 ∧
    (run firstAssignments s).indices 2301 = s.indices 2400+1 ∧
    (run firstAssignments s).indices 2302 = s.indices 2401 ∧
    (run firstAssignments s).indices 2303 = s.indices 2402 ∧
    (run firstAssignments s).indices 2304 = s.indices 2404 ∧
    (run firstAssignments s).indices 2305 = s.indices 2400 ∧
    (run firstAssignments s).indices 2306 = s.indices 2403 ∧
    (run firstAssignments s).indices 2411 = 1 ∧
    (run firstAssignments s).indices 2412 = 2*s.indices 2400 := by
  simp [run,firstAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem second_values (s : MachineState) :
    (run secondAssignments s).indices 2300 = s.indices 2412 ∧
    (run secondAssignments s).indices 2301 = s.indices 2400+s.indices 2411 ∧
    (run secondAssignments s).indices 2302 = s.indices 2401 ∧
    (run secondAssignments s).indices 2303 = s.indices 2402+s.indices 2405 ∧
    (run secondAssignments s).indices 2304 = s.indices 2404 ∧
    (run secondAssignments s).indices 2305 = s.indices 2400 ∧
    (run secondAssignments s).indices 2306 = s.indices 2403+s.indices 2412 := by
  simp [run,secondAssignments,applyAssignment,destination,value]

theorem node_execution (k b next R psrc qsrc W output : ℕ) (hk : 32 ≤ k) (hb : b < 5)
    (hBlock : block k b = call k b next (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k))
    (hPBefore : psrc+4*R ≤ W) (hQBefore : qsrc+2*(R+1) ≤ W) (hOutputBefore : output+2*R ≤ W)
    (p g : Polynomial ℂ) (hg : g.Monic) (hp : p.degree < ((2*R : ℕ) : WithBot ℕ))
    (hBound : g.degree ≤ (R : WithBot ℕ)) (s : MachineState) (hpc : s.pc = address k b)
    (hN : s.indices 2300 = 2*R) (hUq : s.indices 2301 = R+1) (hPBase : s.indices 2302 = psrc)
    (hQBase : s.indices 2303 = qsrc) (hW : s.indices 2304 = W) (hR : s.indices 2305 = R)
    (hOutput : s.indices 2306 = output)
    (hPWords : ∀ i < 2*R, readComplex s.memory psrc i = p.coeff i)
    (hQWords : ∀ i < R+1, readComplex s.memory qsrc i = g.coeff i) :
    ∃ steps final, execute (pairProgram k) steps s = some final ∧ final.pc = address k next ∧
      (∀ i < R, readComplex final.memory output i = (p %ₘ g).coeff i) ∧
      (∀ x, (x < output ∨ output+2*R ≤ x) → (x < W ∨ workspaceEnd k R W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2360 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ NLAFFTClientPolynomialRemainderNodeCalls.divisionClock k (2*R) (R+1) g.natDegree+19*R+50 := by
  have hDegree : g.degree < ((R+1 : ℕ) : WithBot ℕ) :=
    hBound.trans_lt (by exact_mod_cast Nat.lt_succ_self R)
  obtain ⟨t,result,he,hh,hpcResult,ht,hCount,hDestination,hRows,hm,hi,hr⟩ :=
    NLAFFTClientPolynomialRemainderNode.nodeProgram_correct k (2*R) (R+1) psrc qsrc W R output hk
      (by omega) hQBefore hOutputBefore p g hg hp hDegree hBound
      {s with pc := 0} rfl hN hUq hPBase hQBase hW hR hOutput hPWords hQWords
  have hWork := NLAFFTClientPolynomialRemainderNodeBounds.workspaceEnd_le k (2*R) W g.natDegree (R+1) (2*R+1)
    (by omega) (by omega) (by have hd := Polynomial.natDegree_le_of_degree_le hBound;omega)
  refine ⟨t+1,callResult k b next result,
    execute_call k b next (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k) hb hBlock s result hpc t he hh,
    rfl,hRows,?_,hi,hr,by omega⟩
  intro x hOut hWorkspace
  exact hm x hOut (by rcases hWorkspace with h|h;exact Or.inl h;exact Or.inr (hWork.trans h))

end NLAFFTClientPolynomialRemainderPairCalls
