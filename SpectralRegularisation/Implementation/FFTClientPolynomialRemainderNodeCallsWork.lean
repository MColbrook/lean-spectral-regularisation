module

/- Attributed source port of PolynomialRemainderNodeCallsWork; original pinned source SHA256 121d930180715dc1ccbb64373bd58c9a135e621847c579cb58781127cc4fbfb2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderNodeProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderNodeCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAFFTClientPolynomialRemainderNodeProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

def workCapacity (N d : ℕ) : ℕ := NLATruncatedReciprocalMachine.workCapacity (d+1) (N-d)

def workspaceEnd (k N W d : ℕ) : ℕ :=
  W+2*(d+1)+2*N+10*workCapacity N d+NLAQuotientProductClientBackend.scratchWords k (workCapacity N d)

def divisionClock (k N Uq d : ℕ) : ℕ :=
  let P := workCapacity N d
  let K := Nat.clog 2 (max (d+1) (N-d))
  K*(2*NLAQuotientProductClientBackend.rootClock k P+48*P+102)+2*NLAQuotientProductClientBackend.rootClock k P+
    95*P+52*N+11*(N-d)+23*Uq+3*K+366

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b < 6)
    (hBlock : block k b = call k b next (program assignments)) (s : MachineState)
    (hpc : s.pc = address k b) :
    execute (nodeProgram k) (assignments.length+1) s = some (prepared k b next assignments s) := by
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

theorem input_values (s : MachineState) :
    (run inputAssignments s).indices 1041 = s.indices 2300 ∧
    (run inputAssignments s).indices 1045 = s.indices 2301 ∧
    (run inputAssignments s).indices 1040 = s.indices 2302 ∧
    (run inputAssignments s).indices 1044 = s.indices 2303 ∧
    (run inputAssignments s).indices 1047 = s.indices 2304 := by
  simp [run,inputAssignments,applyAssignment,destination,value]

theorem copy_values (s : MachineState) :
    (run copyAssignments s).indices 0 = s.indices 2305 ∧
    (run copyAssignments s).indices 16 = s.indices 2304+2*(s.indices 1043+1) ∧
    (run copyAssignments s).indices 17 = s.indices 2306 ∧
    (run copyAssignments s).indices 7 = 0 := by
  simp [run,copyAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem division_execution (k N Uq psrc qsrc W : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+2*N ≤ W) (hQBefore : qsrc+2*Uq ≤ W)
    (p g : Polynomial ℂ) (hg : g.Monic) (hp : p.degree < (N : WithBot ℕ)) (hq : g.degree < (Uq : WithBot ℕ))
    (s : MachineState) (hpc : s.pc = address k 1) (hN : s.indices 1041 = N) (hUq : s.indices 1045 = Uq)
    (hPBase : s.indices 1040 = psrc) (hQBase : s.indices 1044 = qsrc) (hW : s.indices 1047 = W)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex s.memory qsrc i = g.coeff i) :
    ∃ steps final, execute (nodeProgram k) steps s = some final ∧ final.pc = address k 2 ∧
      final.indices 1043 = g.natDegree ∧
      (∀ i < N, readComplex final.memory (W+2*(g.natDegree+1)) i = (p %ₘ g).coeff i) ∧
      (∀ x, x < W ∨ workspaceEnd k N W g.natDegree ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 1053 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ divisionClock k N Uq g.natDegree+1 := by
  obtain ⟨t,result,he,hh,hpcFinal,hP,hWork,hDegree,hL,hMP,hLP,hPositive,hUpper,hQuot,hRem,hm,hi,hr,ht⟩ :=
    NLAFastMonicDivisionMachine.divisionProgram_correct (NLAQuotientProductClientBackend.rootProgram k)
      (NLAQuotientProductClientBackend.scratchWords k) (NLAQuotientProductClientBackend.rootClock k)
      (NLAQuotientProductClientBackend.productBackend k hk) N Uq psrc qsrc W hPBefore hQBefore p g hg hp hq
      {s with pc := 0} rfl hN hUq hPBase hQBase hW hPWords hQWords
  exact ⟨t+1,callResult k 1 2 result,
    execute_call k 1 2 (divisionCode k) (by decide) rfl s result hpc t he hh,rfl,hDegree,hRem,hm,hi,hr,by
      dsimp only [divisionClock,workCapacity]
      omega⟩

theorem minimum_execution (k : ℕ) (s : MachineState) (hpc : s.pc = address k 3) (hZero : s.indices 7 = 0) :
    ∃ final, execute (nodeProgram k) 3 s = some final ∧ final.pc = address k 4 ∧
      final.indices 1 = min (s.indices 2300) (s.indices 2305) ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, r ≠ 1 → final.indices r = s.indices r) := by
  exact ⟨callResult k 3 4 (minResult {s with pc := 0}),
    execute_call k 3 4 minProgram (by decide) rfl s _ hpc 2 (min_execute _ rfl hZero) (min_halted _),rfl,
    by simp [callResult,NLAToomDFSController.jumpState,relocateState,minResult],rfl,rfl,
    fun r hr => min_indices {s with pc := 0} r hr⟩

theorem pad_execution (k C copiedCount source output : ℕ) (p : Polynomial ℂ)
    (hPrefix : copiedCount ≤ C) (hp : p.degree < (copiedCount : WithBot ℕ)) (hSeparate : output+2*C ≤ source)
    (s : MachineState) (hpc : s.pc = address k 4) (hC : s.indices 0 = C) (hM : s.indices 1 = copiedCount)
    (hSource : s.indices 16 = source) (hOutput : s.indices 17 = output)
    (hWords : ∀ i < copiedCount, readComplex s.memory source i = p.coeff i) :
    ∃ steps final, execute (nodeProgram k) steps s = some final ∧ final.pc = address k 5 ∧
      (∀ i < C, readComplex final.memory output i = p.coeff i) ∧
      final.indices 0 = C ∧ final.indices 17 = output ∧
      (∀ x, x < output ∨ output+2*C ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 34 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 19*C+28 := by
  obtain ⟨t,result,he,hh,hpcFinal,hOut,ht⟩ := NLAPolynomialPadCopy.padCopyProgram_correct C copiedCount source output p
    hPrefix (Or.inr (Or.inl hSeparate)) {s with pc := 0} rfl hC hM hSource hOutput hWords
  have hw := hOut.coefficients
  rw [NLANewtonReciprocal.truncate_eq_self copiedCount p hp] at hw
  exact ⟨t+1,callResult k 4 5 result,
    execute_call k 4 5 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl s result hpc t he hh,
    rfl,hw,hOut.count,hOut.destinationBase,hOut.memory,hOut.indices,hOut.registers,by omega⟩

end NLAFFTClientPolynomialRemainderNodeCalls
