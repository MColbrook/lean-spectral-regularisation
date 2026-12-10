module

public import SpectralRegularisation.Implementation.QuotientFFTCachedWork
public import SpectralRegularisation.Implementation.QuotientFFTGeometryWork
public import SpectralRegularisation.Implementation.QuotientFFTArrayStageWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTProgram NLAQuotientFFTCalls NLAQuotientFFTCached
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec

def bufferSpan (ell D : ℕ) : ℕ := 2*((2^ell)*D)
def arenaEnd (ell D arena : ℕ) : ℕ := arena+4*((2^ell)*D)

def BufferPair (ell D arena dest other : ℕ) : Prop :=
  (dest=arena ∧ other=arena+bufferSpan ell D) ∨
    (dest=arena+bufferSpan ell D ∧ other=arena)

def SourcePosition (stage source current other : ℕ) : Prop :=
  (stage=0 ∧ current=source) ∨ (0 < stage ∧ current=other)

def coefficientClasses (D base : ℕ) (memory : ℕ → ℝ) (q : ℕ) : CoeffRing ℂ D :=
  encoded D (fun i=>readComplex memory base (q*D+i))

structure RunInvariant (ell D step source arena : ℕ) (initial : MachineState)
    (stage current dest other : ℕ) (s : MachineState) : Prop where
  cached : Cached ell D step source arena (2^ell) stage (2^stage) (2^(ell-stage)) current dest other s
  upper : stage ≤ ell
  buffers : BufferPair ell D arena dest other
  sourcePosition : SourcePosition stage source current other
  values : NLAQuotientFFTStockham.Invariant stage (2^(ell-stage)) ((quotientRoot ℂ D)^step)
    (coefficientClasses D source initial.memory) (coefficientClasses D current s.memory)
  memoryFrame : ∀x,x < arena ∨ arenaEnd ell D arena ≤ x → s.memory x=initial.memory x
  indexFrame : ∀i,64000 ≤ i → s.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → s.registers i=initial.registers i

theorem buffer_pair_bounds (ell D arena dest other : ℕ) (h : BufferPair ell D arena dest other) :
    arena ≤ dest ∧ dest+bufferSpan ell D ≤ arenaEnd ell D arena ∧
      arena ≤ other ∧ other+bufferSpan ell D ≤ arenaEnd ell D arena := by
  unfold BufferPair at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    dsimp only [bufferSpan,arenaEnd] <;> omega

theorem buffer_pair_swap (ell D arena dest other : ℕ) (h : BufferPair ell D arena dest other) :
    BufferPair ell D arena other dest := by
  rcases h with ⟨hd,ho⟩|⟨hd,ho⟩
  · exact Or.inr ⟨ho,hd⟩
  · exact Or.inl ⟨ho,hd⟩

theorem buffers_separate (ell D arena source stage current dest other : ℕ)
    (hsource : source+bufferSpan ell D ≤ arena) (hp : BufferPair ell D arena dest other)
    (hc : SourcePosition stage source current other) :
    current+bufferSpan ell D ≤ dest ∨ dest+bufferSpan ell D ≤ current := by
  have hb:=buffer_pair_bounds ell D arena dest other hp
  rcases hc with ⟨_hz,rfl⟩|⟨_hpos,rfl⟩
  · left
    omega
  · rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right;omega
    · left;omega

theorem assignments_high (xs : List NLANaturalIndexCode.Assignment)
    (hx : xs=setupAssignments ∨ xs=allocationAssignments ∨ xs=halfAssignments ∨
      xs=stageAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 64000 ≤ i) :
    (NLANaturalIndexCode.run xs s).indices i=s.indices i := by
  apply NLANaturalIndexCode.run_index_outside
  intro a ha
  have hd : ∀a∈xs,NLANaturalIndexCode.destination a < 64000 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,allocationAssignments,halfAssignments,stageAssignments,
        advanceAssignments,returnAssignments,NLANaturalIndexCode.destination]
  have hda:=hd a ha
  omega

theorem run_indices_congr (xs : List NLANaturalIndexCode.Assignment) (s u : MachineState)
    (h : s.indices=u.indices) :
    (NLANaturalIndexCode.run xs s).indices=(NLANaturalIndexCode.run xs u).indices := by
  induction xs generalizing s u with
  | nil => exact h
  | cons a tail ih =>
      apply ih
      change Function.update s.indices (NLANaturalIndexCode.destination a) (NLANaturalIndexCode.value a s.indices)=
        Function.update u.indices (NLANaturalIndexCode.destination a) (NLANaturalIndexCode.value a u.indices)
      rw [h]

theorem prepared_indices (half power : Program) (b next : ℕ)
    (xs : List NLANaturalIndexCode.Assignment) (s : MachineState) :
    (prepared half power b next xs s).indices=(NLANaturalIndexCode.run xs s).indices := by
  funext i
  rw [prepared_index]
  exact congrFun (run_indices_congr xs {s with pc:=0} s rfl) i

theorem invariant_transfer (ell D step source arena stage current dest other : ℕ)
    (initial s u : MachineState) (h : RunInvariant ell D step source arena initial stage current dest other s)
    (hc : Cached ell D step source arena (2^ell) stage (2^stage) (2^(ell-stage)) current dest other u)
    (hm : u.memory=s.memory) (hn : ∀i,64000 ≤ i → u.indices i=s.indices i)
    (hr : ∀i,10 ≤ i → u.registers i=s.registers i) :
    RunInvariant ell D step source arena initial stage current dest other u := by
  refine ⟨hc,h.upper,h.buffers,h.sourcePosition,?_,?_,?_,?_⟩
  · rw [hm]
    exact h.values
  · intro x hx
    exact (congrFun hm x).trans (h.memoryFrame x hx)
  · intro i hi
    exact (hn i hi).trans (h.indexFrame i hi)
  · intro i hi
    exact (hr i hi).trans (h.realFrame i hi)

theorem pc_invariant (ell D step source arena stage current dest other pc : ℕ)
    (initial s : MachineState) (h : RunInvariant ell D step source arena initial stage current dest other s) :
    RunInvariant ell D step source arena initial stage current dest other {s with pc:=pc} := by
  apply invariant_transfer ell D step source arena stage current dest other initial s _ h
  · exact cached_transfer _ _ _ _ _ _ _ _ _ _ _ _ s _ h.cached (fun _ _=>rfl)
  · rfl
  · exact fun _ _=>rfl
  · exact fun _ _=>rfl

end NLAQuotientFFTInvariant
