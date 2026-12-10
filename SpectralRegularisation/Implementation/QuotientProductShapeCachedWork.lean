module

public import SpectralRegularisation.Implementation.QuotientProductShapeCallsWork
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductShapeCached
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductShapeProgram NLAQuotientProductShapeCalls
open NLAQuotientProductBFSShape

structure Core (h arena : ℕ) (s : MachineState) : Prop where
  exponent_eq : s.indices 73100=h
  arena_eq : s.indices 73102=arena
  zero_eq : s.indices 73290=0
  one_eq : s.indices 73291=1
  two_eq : s.indices 73292=2
  four_eq : s.indices 73293=4
  twelve_eq : s.indices 73294=12
  twenty_eq : s.indices 73295=20
  fft_eq : s.indices 73296=28
  header_eq : s.indices 73297=44
  child_eq : s.indices 73298=256

structure CountData (h arena : ℕ) (s : MachineState) extends Core h arena s : Prop where
  count_eq : s.indices 73101=2^h

structure HalfData (h arena : ℕ) (s : MachineState) extends CountData h arena s : Prop where
  half_eq : s.indices 73200=h/2
  parity_eq : s.indices 73113=h%2
  ceil_eq : s.indices 73201=h/2+h%2
  ell_eq : s.indices 73111=h/2+1
  next_eq : s.indices 73114=nextExponent h
  step_eq : s.indices 73112=runtimeStep h

structure BlockData (h arena : ℕ) (s : MachineState) extends HalfData h arena s : Prop where
  block_eq : s.indices 73107=blockCount h

structure Result (h arena : ℕ) (s : MachineState) extends BlockData h arena s : Prop where
  width_eq : s.indices 73108=blockWidth h
  length_eq : s.indices 73109=transformLength h
  dim_eq : s.indices 73110=coefficientDim h
  childArena_eq : s.indices 73115=arena+256*2^h
  left_eq : s.indices 73116=arena+4*2^h
  right_eq : s.indices 73117=arena+12*2^h
  products_eq : s.indices 73118=arena+20*2^h
  fftArena_eq : s.indices 73119=arena+28*2^h
  headerPtr_eq : s.indices 73120=arena+44*2^h

def CoreKey (i : ℕ) : Prop := i=73100 ∨ i=73102 ∨ 73290 ≤ i
def CountKey (i : ℕ) : Prop := CoreKey i ∨ i=73101
def HalfKey (i : ℕ) : Prop := CountKey i ∨ (73111 ≤ i ∧ i ≤ 73114) ∨ i=73200 ∨ i=73201
def BlockKey (i : ℕ) : Prop := HalfKey i ∨ i=73107

theorem core_transfer (h arena : ℕ) (s u : MachineState) (hc : Core h arena s)
    (hi : ∀i,CoreKey i → u.indices i=s.indices i) : Core h arena u := by
  constructor <;> first
    | exact (hi _ (by simp [CoreKey])).trans hc.exponent_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.arena_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.zero_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.one_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.two_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.four_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.twelve_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.twenty_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.fft_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.header_eq
    | exact (hi _ (by simp [CoreKey])).trans hc.child_eq

theorem count_transfer (h arena : ℕ) (s u : MachineState) (hc : CountData h arena s)
    (hi : ∀i,CountKey i → u.indices i=s.indices i) : CountData h arena u := by
  exact ⟨core_transfer h arena s u hc.toCore (fun i h=>hi i (Or.inl h)),
    (hi _ (by simp [CountKey])).trans hc.count_eq⟩

theorem half_transfer (h arena : ℕ) (s u : MachineState) (hc : HalfData h arena s)
    (hi : ∀i,HalfKey i → u.indices i=s.indices i) : HalfData h arena u := by
  exact ⟨count_transfer h arena s u hc.toCountData (fun i h=>hi i (Or.inl h)),
    (hi _ (by simp [HalfKey])).trans hc.half_eq,(hi _ (by simp [HalfKey])).trans hc.parity_eq,
    (hi _ (by simp [HalfKey])).trans hc.ceil_eq,(hi _ (by simp [HalfKey])).trans hc.ell_eq,
    (hi _ (by simp [HalfKey])).trans hc.next_eq,(hi _ (by simp [HalfKey])).trans hc.step_eq⟩

theorem block_transfer (h arena : ℕ) (s u : MachineState) (hc : BlockData h arena s)
    (hi : ∀i,BlockKey i → u.indices i=s.indices i) : BlockData h arena u := by
  exact ⟨half_transfer h arena s u hc.toHalfData (fun i h=>hi i (Or.inl h)),
    (hi _ (by simp [BlockKey])).trans hc.block_eq⟩

theorem result_transfer (h arena : ℕ) (s u : MachineState) (hc : Result h arena s)
    (hi : ∀i,64000 ≤ i → u.indices i=s.indices i) : Result h arena u := by
  exact ⟨block_transfer h arena s u hc.toBlockData (fun i h=>hi i (by
      simp only [BlockKey,HalfKey,CountKey,CoreKey] at h;omega)),
    (hi _ (by omega)).trans hc.width_eq,(hi _ (by omega)).trans hc.length_eq,
    (hi _ (by omega)).trans hc.dim_eq,(hi _ (by omega)).trans hc.childArena_eq,
    (hi _ (by omega)).trans hc.left_eq,(hi _ (by omega)).trans hc.right_eq,
    (hi _ (by omega)).trans hc.products_eq,(hi _ (by omega)).trans hc.fftArena_eq,
    (hi _ (by omega)).trans hc.headerPtr_eq⟩

theorem setup_ready (h arena : ℕ) (s : MachineState)
    (hh : s.indices 73100=h) (ha : s.indices 73102=arena) :
    Core h arena (run setupAssignments s) ∧ (run setupAssignments s).indices 62300=h := by
  constructor
  · constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hh,ha]
  · simp [setupAssignments,run,applyAssignment,value,destination,hh]

theorem count_ready (h arena : ℕ) (s : MachineState) (hc : Core h arena s)
    (hn : s.indices 62301=2^h) :
    CountData h arena (run countAssignments s) ∧ (run countAssignments s).indices 62200=h := by
  constructor
  · constructor
    · constructor <;> simp [countAssignments,run,applyAssignment,value,destination,hc.exponent_eq,
        hc.arena_eq,hc.zero_eq,hc.one_eq,hc.two_eq,hc.four_eq,hc.twelve_eq,hc.twenty_eq,
        hc.fft_eq,hc.header_eq,hc.child_eq]
    · simp [countAssignments,run,applyAssignment,value,destination,hn,hc.zero_eq]
  · simp [countAssignments,run,applyAssignment,value,destination,hc.exponent_eq,hc.zero_eq]

theorem half_ready (h arena : ℕ) (s : MachineState) (hc : CountData h arena s)
    (hq : s.indices 62201=h/2) (hr : s.indices 62202=h%2) :
    HalfData h arena (run halfAssignments s) ∧ (run halfAssignments s).indices 62300=h/2 := by
  have hs : ∀i, i ≠ 73200 → i ≠ 73113 → i ≠ 73201 → i ≠ 73111 → i ≠ 73114 → i ≠ 73112 → i ≠ 62300 →
      (run halfAssignments s).indices i=s.indices i := by
    intro i h0 h1 h2 h3 h4 h5 h6
    apply run_index_outside
    simp [halfAssignments,destination,h0,h1,h2,h3,h4,h5,h6]
  constructor
  · constructor
    · exact ⟨⟨(hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.exponent_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.arena_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.zero_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.one_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.two_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.four_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.twelve_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.twenty_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.fft_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.header_eq,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.child_eq⟩,
        (hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.count_eq⟩
    all_goals simp [halfAssignments,run,applyAssignment,value,destination,hq,hr,hc.zero_eq,hc.one_eq,
      hc.two_eq,nextExponent,runtimeStep] <;> omega
  · simp [halfAssignments,run,applyAssignment,value,destination,hq,hc.zero_eq]

theorem block_ready (h arena : ℕ) (s : MachineState) (hc : HalfData h arena s)
    (hm : s.indices 62301=blockCount h) :
    BlockData h arena (run blockAssignments s) ∧
      (run blockAssignments s).indices 62300=h/2+h%2 := by
  constructor
  · constructor
    · apply half_transfer h arena s _ hc
      intro i hi
      apply run_index_outside
      simp [blockAssignments,destination]
      simp only [HalfKey,CountKey,CoreKey] at hi
      omega
    · simp [blockAssignments,run,applyAssignment,value,destination,hm,hc.zero_eq]
  · simp [blockAssignments,run,applyAssignment,value,destination,hc.ceil_eq,hc.zero_eq]

theorem layout_ready (h arena : ℕ) (s : MachineState) (hc : BlockData h arena s)
    (hb : s.indices 62301=blockWidth h) : Result h arena (run layoutAssignments s) := by
  constructor
  · apply block_transfer h arena s _ hc
    intro i hi
    apply run_index_outside
    intro x hx
    simp only [layoutAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [destination] <;> simp only [BlockKey,HalfKey,CountKey,CoreKey] at hi <;> omega
  all_goals simp [layoutAssignments,run,applyAssignment,value,destination,hb,hc.zero_eq,hc.two_eq,
    hc.four_eq,hc.twelve_eq,hc.twenty_eq,hc.fft_eq,hc.header_eq,hc.child_eq,hc.count_eq,
    hc.arena_eq,hc.block_eq,transformLength,coefficientDim] <;> ring

def Protected (i : ℕ) : Prop :=
  64000 ≤ i ∧ (i<73101 ∨ (73102 ≤ i ∧ i ≤ 73106) ∨ 73300 ≤ i)

theorem assignments_frame (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=countAssignments ∨ xs=halfAssignments ∨
      xs=blockAssignments ∨ xs=layoutAssignments) (s : MachineState)
    (i : ℕ) (hi : Protected i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro x hmem
  have hd : ∀x∈xs,destination x <64000 ∨ (73101 ≤ destination x ∧ destination x<73300 ∧
      (destination x<73102 ∨ 73106<destination x)) := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,countAssignments,halfAssignments,blockAssignments,layoutAssignments,destination]
  have hdx:=hd x hmem
  unfold Protected at hi
  omega

theorem prepared_indices (k next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared k next xs s).indices=(run xs s).indices := by
  funext i
  rw [prepared_index]
  exact congrFun (NLAQuotientPolynomialPackingCached.run_indices_congr xs {s with pc:=0} s rfl) i

end NLAQuotientProductShapeCached
