module

public import SpectralRegularisation.Implementation.QuotientFFTStageGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientFFTStageProgram NLAQuotientFFTStageCalls NLAQuotientFFTStageCached
open NLAQuotientFFTStageGeometry NLARootQuotientFFTSignedRotation

def Before (t j a b : ℕ) : Prop := a < t ∨ a=t ∧ b < j

def plusValue (D M g step source : ℕ) (memory : ℕ → ℝ) (t j i : ℕ) : ℂ :=
  readComplex memory source ((t*M+j)*D+i)+
    rotate D (step*(g*j)) (fun k=>readComplex memory source (((t+g)*M+j)*D+k)) i

def minusValue (D M g step source : ℕ) (memory : ℕ → ℝ) (t j i : ℕ) : ℂ :=
  readComplex memory source ((t*M+j)*D+i)-
    rotate D (step*(g*j)) (fun k=>readComplex memory source (((t+g)*M+j)*D+k)) i

structure Invariant (D M g step source output : ℕ) (initial : MachineState)
    (t j : ℕ) (s : MachineState) : Prop where
  cached : Cached D M g step source output t j s
  plus : ∀a,a < g → ∀b,b < M → Before t j a b → ∀i,i < D →
    readComplex s.memory output ((a*(2*M)+b)*D+i)=plusValue D M g step source initial.memory a b i
  minus : ∀a,a < g → ∀b,b < M → Before t j a b → ∀i,i < D →
    readComplex s.memory output ((a*(2*M)+b+M)*D+i)=minusValue D M g step source initial.memory a b i
  memoryFrame : ∀x,x < output ∨ output+bufferWords D M g ≤ x → s.memory x=initial.memory x
  indexFrame : ∀i,62100 ≤ i → s.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → s.registers i=initial.registers i

structure ButterflyResult (D shift left right low high : ℕ) (initial final : MachineState) : Prop where
  plus : ∀i,i < D → readComplex final.memory low i=
    readComplex initial.memory left i+rotate D shift (fun k=>readComplex initial.memory right k) i
  minus : ∀i,i < D → readComplex final.memory high i=
    readComplex initial.memory left i-rotate D shift (fun k=>readComplex initial.memory right k) i
  memoryFrame : ∀x,(x < low ∨ low+2*D ≤ x) → (x < high ∨ high+2*D ≤ x) →
    final.memory x=initial.memory x
  indices : ∀i,i < 62006 ∨ 62015 ≤ i → final.indices i=initial.indices i
  reals : ∀i,10 ≤ i → final.registers i=initial.registers i

theorem run_indices_congr (xs : List Assignment) (s u : MachineState) (h : s.indices=u.indices) :
    (run xs s).indices=(run xs u).indices := by
  induction xs generalizing s u with
  | nil => exact h
  | cons a tail ih =>
      apply ih
      change Function.update s.indices (destination a) (value a s.indices)=
        Function.update u.indices (destination a) (value a u.indices)
      rw [h]

theorem prepared_indices (leaf : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared leaf b next xs s).indices=(run xs s).indices := by
  funext i
  rw [prepared_index]
  exact congrFun (run_indices_congr xs {s with pc:=0} s rfl) i

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=resetAssignments ∨ xs=leafAssignments)
    (s : MachineState) (i : ℕ) (hi : 62100 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀a∈xs,destination a < 62100 := by
    rcases hx with rfl|rfl|rfl <;> simp [setupAssignments,resetAssignments,leafAssignments,destination]
  have hda:=hd a ha
  omega

theorem transfer (D M g step source output t j : ℕ) (initial s u : MachineState)
    (h : Invariant D M g step source output initial t j s)
    (hc : Cached D M g step source output t j u) (hm : u.memory=s.memory)
    (hn : ∀i,62100 ≤ i → u.indices i=s.indices i)
    (hr : ∀i,10 ≤ i → u.registers i=s.registers i) :
    Invariant D M g step source output initial t j u := by
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · intro a ha b hb hd i hi
    rw [hm]
    exact h.plus a ha b hb hd i hi
  · intro a ha b hb hd i hi
    rw [hm]
    exact h.minus a ha b hb hd i hi
  · intro x hx
    rw [hm]
    exact h.memoryFrame x hx
  · intro i hi
    exact (hn i hi).trans (h.indexFrame i hi)
  · intro i hi
    exact (hr i hi).trans (h.realFrame i hi)

theorem pc_invariant (D M g step source output t j pc : ℕ) (initial s : MachineState)
    (h : Invariant D M g step source output initial t j s) :
    Invariant D M g step source output initial t j {s with pc:=pc} := by
  apply transfer D M g step source output t j initial s _ h
  · exact cached_transfer D M g step source output t j s _ h.cached (fun _ _=>rfl)
  · rfl
  · exact fun _ _=>rfl
  · exact fun _ _=>rfl

theorem prepared_invariant (leaf : Program) (b next D M g step source output t j : ℕ)
    (xs : List Assignment) (hx : xs=setupAssignments ∨ xs=resetAssignments ∨ xs=leafAssignments)
    (initial s : MachineState) (h : Invariant D M g step source output initial t j s)
    (hc : Cached D M g step source output t j (run xs s)) :
    Invariant D M g step source output initial t j (prepared leaf b next xs s) := by
  apply transfer D M g step source output t j initial s _ h
  · apply cached_transfer D M g step source output t j (run xs s) _ hc
    intro i hi
    exact congrFun (prepared_indices leaf b next xs s) i
  · exact prepared_memory leaf b next xs s
  · intro i hi
    rw [prepared_index]
    exact assignments_high xs hx {s with pc:=0} i hi
  · intro i hi
    exact congrFun (prepared_reals leaf b next xs s) i

theorem setup_invariant (leaf : Program) (D M g step source output : ℕ) (s : MachineState)
    (hD : s.indices 55100=D) (hM : s.indices 55101=M) (hg : s.indices 55102=g)
    (hs : s.indices 55103=step) (hsrc : s.indices 55104=source) (hout : s.indices 55105=output) :
    Invariant D M g step source output s 0 0 (prepared leaf 0 1 setupAssignments s) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply cached_transfer D M g step source output 0 0 (run setupAssignments s) _
      (setup_cached D M g step source output s hD hM hg hs hsrc hout)
    intro i hi
    exact congrFun (prepared_indices leaf 0 1 setupAssignments s) i
  · intro a ha b hb hd i hi
    simp only [Before] at hd
    omega
  · intro a ha b hb hd i hi
    simp only [Before] at hd
    omega
  · intro x hx
    exact congrFun (prepared_memory leaf 0 1 setupAssignments s) x
  · intro i hi
    rw [prepared_index]
    exact assignments_high setupAssignments (Or.inl rfl) {s with pc:=0} i hi
  · intro i hi
    exact congrFun (prepared_reals leaf 0 1 setupAssignments s) i

theorem before_succ (t j a b : ℕ) : Before (t+1) 0 a b ↔ Before t j a b ∨ a=t ∧ j ≤ b := by
  unfold Before
  omega

theorem past_vector_distinct (M t j a b e f : ℕ) (hb : b < M) (hj : j < M)
    (he : e < 2) (hf : f < 2) (hbefore : Before t j a b) :
    a*(2*M)+b+e*M ≠ t*(2*M)+j+f*M := by
  interval_cases e <;> interval_cases f <;> rcases hbefore with hlt|⟨rfl,hblt⟩
  all_goals first | (have hm:=Nat.mul_le_mul_right (2*M) (Nat.succ_le_of_lt hlt);nlinarith) | nlinarith

theorem butterfly_cached (D M g step source output t j shift left right low high : ℕ)
    (s u : MachineState) (h : Cached D M g step source output t j s)
    (hu : ButterflyResult D shift left right low high s u) :
    Cached D M g step source output t j u := by
  apply cached_transfer D M g step source output t j s u h
  intro i hi
  apply hu.indices
  left
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

end NLAQuotientFFTStageInvariant
