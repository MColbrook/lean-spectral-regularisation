module

public import SpectralRegularisation.Implementation.PhaseRadialCircleProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRadialCircleSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseRadialCircleProgram

structure Cache (K source B : ℕ) (s : MachineState) : Prop where
  count : s.indices 40300=K
  source : s.indices 40301=source
  arena : s.indices 40302=B
  zero : s.indices 40303=0
  two : s.indices 40305=2

theorem cache_transfer (K source B : ℕ) (s t : MachineState) (h : Cache K source B s)
    (hf : ∀ i∈[40300,40301,40302,40303,40305],t.indices i=s.indices i) : Cache K source B t :=
  ⟨(hf _ (by simp)).trans h.count,(hf _ (by simp)).trans h.source,
    (hf _ (by simp)).trans h.arena,(hf _ (by simp)).trans h.zero,(hf _ (by simp)).trans h.two⟩

def prepared (k next : ℕ) (a : List Assignment) (s : MachineState) : MachineState :=
  callResult k next (run a {s with pc:=0})

theorem assignments_execute (k b next : ℕ) (a : List Assignment) (hb : b<6)
    (hBlock : block k b=call k b next (program a)) (s : MachineState)
    (hp : s.pc=address k b) :
    execute (radialCircleProgram k) (a.length+1) s=some (prepared k next a s) := by
  obtain ⟨he,hh,hpf⟩:=program_correct a {s with pc:=0} rfl
  exact execute_call k b next (program a) hb hBlock s _ hp a.length he hh

theorem prepared_memory (k next : ℕ) (a : List Assignment) (s : MachineState) :
    (prepared k next a s).memory=s.memory := run_memory a {s with pc:=0}

theorem prepared_reals (k next : ℕ) (a : List Assignment) (s : MachineState) :
    (prepared k next a s).registers=s.registers := run_reals a {s with pc:=0}

theorem prepared_high (k next i : ℕ) (a : List Assignment) (s : MachineState)
    (hi : 40400 ≤ i) (ha : a=copyAssignments ∨ a=weightAssignments) :
    (prepared k next a s).indices i=s.indices i := by
  apply run_index_outside a {s with pc:=0} i
  rcases ha with rfl|rfl <;> simp [copyAssignments,weightAssignments,destination] <;> omega

theorem copy_values (k K source B : ℕ) (s : MachineState)
    (hK : s.indices 40300=K) (hS : s.indices 40301=source) (hB : s.indices 40302=B) :
    Cache K source B (prepared k 1 copyAssignments s) ∧
      (prepared k 1 copyAssignments s).indices 0=K ∧
      (prepared k 1 copyAssignments s).indices 1=K ∧
      (prepared k 1 copyAssignments s).indices 16=source ∧
      (prepared k 1 copyAssignments s).indices 17=B := by
  constructor
  · constructor <;> simp [prepared,callResult,run,copyAssignments,applyAssignment,destination,value,hK,hS,hB]
  · simp [prepared,callResult,run,copyAssignments,applyAssignment,destination,value,hK,hS,hB]

def scaleReady (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=address k 3,
    indices:=Function.update s.indices 15 (s.indices 40302+s.indices 40303),
    registers:=Function.update (Function.update s.registers 8 1) 9 (s.registers 43)}

theorem scaleSetup_execute (k : ℕ) (s : MachineState) (hp : s.pc=address k 2) :
    execute (radialCircleProgram k) 3 s=some (scaleReady k s) := by
  have hf (i : ℕ) (hi : i<3) : (radialCircleProgram k)[address k 2+i]?=(scaleSetup k)[i]? := by
    rw [program_split k 2 (by decide),List.append_assoc,
      List.getElem?_append_right (by rw [beforeBlocks_length k 2 (by decide)];omega),
      beforeBlocks_length k 2 (by decide),Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa [block,scaleSetup] using hi)
  have h0:=hf 0 (by decide);have h1:=hf 1 (by decide);have h2:=hf 2 (by decide)
  simp only [Nat.add_zero] at h0
  norm_num [scaleSetup] at h0 h1 h2
  simp [execute,step,hp,h0,h1,h2,scaleReady]

theorem scaleReady_cache (k K source B : ℕ) (s : MachineState) (h : Cache K source B s) :
    Cache K source B (scaleReady k s) := by
  apply cache_transfer K source B s _ h
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  simp [scaleReady,Function.update_of_ne (by omega : i≠15)]

theorem weight_values (k K source B : ℕ) (s : MachineState) (h : Cache K source B s) :
    (prepared k 5 weightAssignments s).indices 40000=K ∧
      (prepared k 5 weightAssignments s).indices 40001=B ∧
      (prepared k 5 weightAssignments s).indices 40002=B+2*K := by
  simp [prepared,callResult,run,weightAssignments,applyAssignment,destination,value,h.count,h.arena,h.zero,h.two,Nat.mul_comm]

theorem natDegree_lt_of_degree_lt (K : ℕ) (hK : 0<K) (p : Polynomial ℂ)
    (hp : p.degree<(K:WithBot ℕ)) : p.natDegree<K := by
  by_cases hz : p=0
  · simpa [hz] using hK
  · by_contra hn
    have hle : K ≤ p.natDegree := by omega
    have hc : p.coeff p.natDegree=0 := (Polynomial.degree_lt_iff_coeff_zero p K).mp hp p.natDegree hle
    exact (Polynomial.leadingCoeff_ne_zero.mpr hz) (by simpa only [Polynomial.coeff_natDegree] using hc)

end NLAPhaseRadialCircleSetup
