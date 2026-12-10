module

public import SpectralRegularisation.Implementation.PhaseTwinEvaluationMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTwinEvaluationCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseTwinEvaluationProgram
open NLAMultipointAllocationResult

def prepared (k b next : ℕ) (a : List Assignment) (s : MachineState) : MachineState :=
  callResult k next (run a {s with pc:=0})

theorem assignments_execute (k b next : ℕ) (a : List Assignment) (hb : b<7)
    (hBlock : block k b=call k b next (program a)) (s : MachineState)
    (hp : s.pc=address k b) :
    execute (twinProgram k) (a.length+1) s=some (prepared k b next a s) := by
  obtain ⟨he,hh,hpf⟩:=program_correct a {s with pc:=0} rfl
  exact execute_call k b next (program a) hb hBlock s _ hp a.length he hh

theorem prepared_memory (k b next : ℕ) (a : List Assignment) (s : MachineState) :
    (prepared k b next a s).memory=s.memory := by
  unfold prepared callResult
  exact run_memory a {s with pc:=0}

theorem prepared_registers (k b next : ℕ) (a : List Assignment) (s : MachineState) :
    (prepared k b next a s).registers=s.registers := by
  unfold prepared callResult
  exact run_reals a {s with pc:=0}

theorem prepared_index (k b next i : ℕ) (a : List Assignment) (s : MachineState)
    (hi : ∀ x∈a,i≠destination x) : (prepared k b next a s).indices i=s.indices i := by
  unfold prepared callResult
  exact run_index_outside a {s with pc:=0} i hi

theorem prepared_high (k b next i : ℕ) (a : List Assignment) (s : MachineState)
    (hi : 40250 ≤ i) (ha : a=pAssignments k ∨ a=qAssignments ∨ a=trialAssignments) :
    (prepared k b next a s).indices i=s.indices i := by
  apply prepared_index
  rcases ha with rfl|rfl|rfl <;>
    simp [pAssignments,qAssignments,trialAssignments,destination] <;> omega

theorem multipoint_call (k b next N m ps nodes B : ℕ) (hk : 2 ≤ k)
    (hb : b<7) (hBlock : block k b=call k b next (NLAPolynomialMultipointProgram.rootProgram k))
    (p : Polynomial ℂ) (points : ℕ → ℂ) (hDegree : p.degree<(N:WithBot ℕ))
    (hPBefore : ps+2*N ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (s : MachineState) (hp : s.pc=address k b) (hN : s.indices 0=N) (hm : s.indices 1=m)
    (hP : s.indices 15=ps) (hNodes : s.indices 16=nodes) (hB : s.indices 17=B)
    (hPWords : ∀ i<N,NLAPolynomialDegree.readComplex s.memory ps i=p.coeff i)
    (hWords : ∀ i<m,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ ticks f,execute (twinProgram k) ticks s=some f ∧ f.pc=address k next ∧
      ticks ≤ NLAPolynomialMultipointExecution.multipointClock k N m+1 ∧
      f.indices 2605=2^Nat.clog 2 m ∧ f.indices 2616=compactFront k m B ∧
      f.indices 2636=outputBase k m B ∧
      B ≤ outputBase k m B ∧ outputBase k m B+2*m ≤ compactFront k m B ∧
      compactFront k m B ≤ arenaEnd k N m B ∧
      (∀ i<m,NLAPolynomialDegree.readComplex f.memory (outputBase k m B) i=p.eval (points i)) ∧
      (∀ x : ℕ,x<B ∨ arenaEnd k N m B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,2700 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ,32 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t,u,he,hh,hpu,ht,hLeaves,hFront,hOut,hStart,hSpan,hEnd,hValues,hFrame,hi,hr⟩:=
    multipointProgram_allocated k N m ps nodes B hk p points hDegree hPBefore hNodesBefore
      {s with pc:=0} rfl hN hm hP hNodes hB hPWords hWords
  refine ⟨t+1,callResult k next u,execute_call k b next _ hb hBlock s u hp t he hh,rfl,
    by omega,hLeaves,hFront,hOut,hStart,hSpan,hEnd,?_,hFrame,hi,hr⟩
  intro i hmi
  simpa only [callResult,hOut] using hValues i hmi

def phaseReady (k : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=address k 6,registers:=Function.update s.registers 31 (s.registers 44)}

theorem denominator_execute (k : ℕ) (s : MachineState) (hp : s.pc=address k 5) :
    execute (twinProgram k) 1 s=some (phaseReady k s) := by
  have hf : (twinProgram k)[address k 5]?=some (.copy 31 44 (address k 6)) := by
    rw [program_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5) (.copy 31 44 (address k 6))
  simp [execute,step,hp,hf,phaseReady]

end NLAPhaseTwinEvaluationCalls
