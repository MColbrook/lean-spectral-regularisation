module

public import SpectralRegularisation.Implementation.QuotientProductDFSCallsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSLayoutWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSCached
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductBFSShape

structure Globals (h arena a b : ℕ) (s : MachineState) : Prop where
 exponent_eq : s.indices 73000=h
 arena_eq : s.indices 73001=arena
 left_eq : s.indices 73002=a
 right_eq : s.indices 73003=b
 zero_eq : s.indices 73090=0
 one_eq : s.indices 73091=1
 two_eq : s.indices 73092=2
 six_eq : s.indices 73093=6
 space_eq : s.indices 73094=256
 twiceSpace_eq : s.indices 73095=512

structure NodeData (h arena S : ℕ) (s : MachineState) : Prop where
 shape : NLAQuotientProductShapeCached.Result h arena s
 stack_eq : s.indices 73103=S

theorem globals_transfer (h arena a b : ℕ) (s u : MachineState) (hg : Globals h arena a b s)
    (hi : ∀i,73000 ≤ i → i<73100 → u.indices i=s.indices i) : Globals h arena a b u := by
 exact ⟨(hi _ (by omega) (by omega)).trans hg.exponent_eq,
  (hi _ (by omega) (by omega)).trans hg.arena_eq,
  (hi _ (by omega) (by omega)).trans hg.left_eq,
  (hi _ (by omega) (by omega)).trans hg.right_eq,
  (hi _ (by omega) (by omega)).trans hg.zero_eq,
  (hi _ (by omega) (by omega)).trans hg.one_eq,
  (hi _ (by omega) (by omega)).trans hg.two_eq,
  (hi _ (by omega) (by omega)).trans hg.six_eq,
  (hi _ (by omega) (by omega)).trans hg.space_eq,
  (hi _ (by omega) (by omega)).trans hg.twiceSpace_eq⟩

def ShapeKey (i : ℕ) : Prop :=
 i=73100 ∨ i=73101 ∨ i=73102 ∨ (73107 ≤ i ∧ i ≤ 73120) ∨
 i=73200 ∨ i=73201 ∨ (73290 ≤ i ∧ i ≤ 73298)
def NodeKey (i : ℕ) : Prop := ShapeKey i ∨ i=73103

theorem shape_transfer (h arena : ℕ) (s u : MachineState)
    (hr : NLAQuotientProductShapeCached.Result h arena s)
    (hi : ∀i,ShapeKey i → u.indices i=s.indices i) :
    NLAQuotientProductShapeCached.Result h arena u := by
 have hc : NLAQuotientProductShapeCached.Core h arena u :=
  ⟨(hi 73100 (by simp [ShapeKey])).trans hr.exponent_eq,
   (hi 73102 (by simp [ShapeKey])).trans hr.arena_eq,
   (hi 73290 (by simp [ShapeKey])).trans hr.zero_eq,
   (hi 73291 (by simp [ShapeKey])).trans hr.one_eq,
   (hi 73292 (by simp [ShapeKey])).trans hr.two_eq,
   (hi 73293 (by simp [ShapeKey])).trans hr.four_eq,
   (hi 73294 (by simp [ShapeKey])).trans hr.twelve_eq,
   (hi 73295 (by simp [ShapeKey])).trans hr.twenty_eq,
   (hi 73296 (by simp [ShapeKey])).trans hr.fft_eq,
   (hi 73297 (by simp [ShapeKey])).trans hr.header_eq,
   (hi 73298 (by simp [ShapeKey])).trans hr.child_eq⟩
 have hcount : NLAQuotientProductShapeCached.CountData h arena u :=
  ⟨hc,(hi 73101 (by simp [ShapeKey])).trans hr.count_eq⟩
 have hhalf : NLAQuotientProductShapeCached.HalfData h arena u :=
  ⟨hcount,(hi 73200 (by simp [ShapeKey])).trans hr.half_eq,
   (hi 73113 (by simp [ShapeKey])).trans hr.parity_eq,
   (hi 73201 (by simp [ShapeKey])).trans hr.ceil_eq,
   (hi 73111 (by simp [ShapeKey])).trans hr.ell_eq,
   (hi 73114 (by simp [ShapeKey])).trans hr.next_eq,
   (hi 73112 (by simp [ShapeKey])).trans hr.step_eq⟩
 have hblock : NLAQuotientProductShapeCached.BlockData h arena u :=
  ⟨hhalf,(hi 73107 (by simp [ShapeKey])).trans hr.block_eq⟩
 exact ⟨hblock,(hi 73108 (by simp [ShapeKey])).trans hr.width_eq,
   (hi 73109 (by simp [ShapeKey])).trans hr.length_eq,
   (hi 73110 (by simp [ShapeKey])).trans hr.dim_eq,
   (hi 73115 (by simp [ShapeKey])).trans hr.childArena_eq,
   (hi 73116 (by simp [ShapeKey])).trans hr.left_eq,
   (hi 73117 (by simp [ShapeKey])).trans hr.right_eq,
   (hi 73118 (by simp [ShapeKey])).trans hr.products_eq,
   (hi 73119 (by simp [ShapeKey])).trans hr.fftArena_eq,
   (hi 73120 (by simp [ShapeKey])).trans hr.headerPtr_eq⟩

theorem node_transfer (h arena S : ℕ) (s u : MachineState) (hn : NodeData h arena S s)
    (hi : ∀i,NodeKey i → u.indices i=s.indices i) : NodeData h arena S u := by
 exact ⟨shape_transfer h arena s u hn.shape (fun i hii=>hi i (Or.inl hii)),
  (hi _ (Or.inr rfl)).trans hn.stack_eq⟩

theorem nodeKey_high (i : ℕ) (hi : NodeKey i) : 73100 ≤ i := by
 simp only [NodeKey,ShapeKey,NLAQuotientProductShapeCached.BlockKey,
  NLAQuotientProductShapeCached.HalfKey,NLAQuotientProductShapeCached.CountKey,
  NLAQuotientProductShapeCached.CoreKey] at hi
 omega

theorem root_ready (h arena a b : ℕ) (s : MachineState)
    (hh : s.indices 73100=h) (ha : s.indices 73102=arena)
    (hA : s.indices 73104=a) (hB : s.indices 73105=b) :
    Globals h arena a b (run rootAssignments s) ∧
     (run rootAssignments s).indices 73100=h ∧ (run rootAssignments s).indices 73102=arena ∧
     (run rootAssignments s).indices 73104=a ∧ (run rootAssignments s).indices 73105=b ∧
     (run rootAssignments s).indices 73103=1 := by
 constructor
 · constructor <;> simp [rootAssignments,run,applyAssignment,value,destination,hh,ha,hA,hB]
 · simp [rootAssignments,run,applyAssignment,value,destination,hh,ha,hA,hB]

theorem prepared_indices (k next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared k next xs s).indices=(run xs s).indices := by
 funext i
 rw [prepared_index]
 exact congrFun (NLAQuotientPolynomialPackingCached.run_indices_congr xs {s with pc:=0} s rfl) i

theorem low_assignments (xs : List Assignment)
    (hx : xs=baseAssignments ∨ (∃a b,xs=packAssignments a b) ∨
      (∃a,xs=fftAssignments a) ∨ (∃a,xs=copyAssignments a) ∨ xs=decoderAssignments)
    (s : MachineState) (i : ℕ) (hi : 73000 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro x hmem
 have hd : ∀x∈xs,destination x<73000 := by
  rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩|rfl <;>
   simp [baseAssignments,packAssignments,fftAssignments,copyAssignments,decoderAssignments,destination]
 have hdx:=hd x hmem
 omega

theorem base_ready (hRoot arenaRoot aRoot bRoot h arena S a b : ℕ) (s : MachineState)
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (ha : s.indices 73104=a) (hb : s.indices 73105=b) :
    let u:=run baseAssignments s
    u.indices 71000=2^h ∧ u.indices 71001=a ∧ u.indices 71002=b ∧
    u.indices 71003=arena ∧ u.indices 71004=arena+4*2^h := by
 simp [baseAssignments,run,applyAssignment,value,destination,hn.shape.count_eq,
  hn.shape.arena_eq,hn.shape.left_eq,hg.zero_eq,ha,hb]

theorem pack_ready (hRoot arenaRoot aRoot bRoot h arena S input output source target : ℕ)
    (s : MachineState) (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hinput : input=73104 ∨ input=73105) (houtput : output=73116 ∨ output=73117)
    (hi : s.indices input=source) (ho : s.indices output=target) :
    let u:=run (packAssignments input output) s
    u.indices 66000=blockCount h ∧ u.indices 66001=blockWidth h ∧
      u.indices 66002=source ∧ u.indices 66003=target := by
 rcases hinput with rfl|rfl <;> rcases houtput with rfl|rfl <;>
  simp [packAssignments,run,applyAssignment,value,destination,hn.shape.block_eq,
   hn.shape.width_eq,hg.zero_eq,hi,ho]

theorem fft_ready (hRoot arenaRoot aRoot bRoot h arena S input source : ℕ)
    (s : MachineState) (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hinput : input=73116 ∨ input=73117 ∨ input=73118) (hi : s.indices input=source) :
    let u:=run (fftAssignments input) s
    u.indices 63000=h/2+1 ∧ u.indices 63001=coefficientDim h ∧
      u.indices 63002=runtimeStep h ∧ u.indices 63003=source ∧
      u.indices 63004=arena+28*2^h := by
 rcases hinput with rfl|rfl|rfl <;>
  simp [fftAssignments,run,applyAssignment,value,destination,hn.shape.ell_eq,
   hn.shape.dim_eq,hn.shape.step_eq,hn.shape.fftArena_eq,hg.zero_eq,hi]

theorem copy_ready (hRoot arenaRoot aRoot bRoot h arena S output target source : ℕ)
    (s : MachineState) (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (houtput : output=73116 ∨ output=73117) (hi : s.indices 15=source)
    (ho : s.indices output=target) :
    let u:=run (copyAssignments output) s
    u.indices 0=transformLength h*coefficientDim h ∧
      u.indices 16=source ∧ u.indices 17=target ∧ u.indices 20=1 := by
 rcases houtput with rfl|rfl <;>
  simp [copyAssignments,run,applyAssignment,value,destination,hn.shape.length_eq,
   hn.shape.dim_eq,hg.zero_eq,hg.one_eq,hi,ho]

theorem decoder_ready (hRoot arenaRoot aRoot bRoot h arena S source : ℕ)
    (s : MachineState) (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hi : s.indices 15=source) :
    let u:=run decoderAssignments s
    u.indices 65000=transformLength h ∧ u.indices 65001=blockWidth h ∧
      u.indices 65002=source ∧ u.indices 65003=arena := by
 simp [decoderAssignments,run,applyAssignment,value,destination,hn.shape.length_eq,
  hn.shape.width_eq,hn.shape.arena_eq,hg.zero_eq,hi]


theorem descend_ready (hRoot arenaRoot aRoot bRoot h arena S q : ℕ) (s : MachineState)
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hq : s.indices 73106=q) :
    let u:=run descendAssignments s
    u.indices 73100=nextExponent h ∧ u.indices 73102=arena+256*2^h ∧
      u.indices 73103=2*S+h%2 ∧
      u.indices 73104=arena+4*2^h+2*q*coefficientDim h ∧
      u.indices 73105=arena+12*2^h+2*q*coefficientDim h := by
 simp [descendAssignments,run,applyAssignment,value,destination,hg.zero_eq,hg.two_eq,
  hn.stack_eq,hn.shape.parity_eq,hn.shape.dim_eq,hn.shape.left_eq,hn.shape.right_eq,
  hn.shape.next_eq,hn.shape.childArena_eq,hq]
 constructor <;> ring

theorem restore_ready (hRoot arenaRoot aRoot bRoot childH childArena S : ℕ) (s : MachineState)
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData childH childArena S s) :
    let u:=run restoreAssignments s
    u.indices 73800=childArena ∧ u.indices 73801=childH ∧ u.indices 62200=S := by
 simp [restoreAssignments,run,applyAssignment,value,destination,hg.zero_eq,
  hn.shape.arena_eq,hn.shape.exponent_eq,hn.stack_eq]

theorem exponent_ready (hRoot arenaRoot aRoot bRoot h S : ℕ) (s : MachineState)
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hh : s.indices 73801=nextExponent h)
    (hS : s.indices 62201=S) (hr : s.indices 62202=h%2) :
    let u:=run exponentAssignments s
    u.indices 73100=h ∧ u.indices 73103=S ∧ u.indices 62300=h := by
 have he : 2*(nextExponent h-1)-h%2=h:=NLAQuotientProductDFSLayout.recover_exponent h
 simp [exponentAssignments,run,applyAssignment,value,destination,hg.zero_eq,hg.one_eq,
  hg.two_eq,hh,hS,hr,show (nextExponent h-1)*2=2*(nextExponent h-1) from Nat.mul_comm _ _,he]

theorem arena_ready (hRoot arenaRoot aRoot bRoot h arena : ℕ) (s : MachineState)
    (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (ha : s.indices 73800=arena+256*2^h) (hN : s.indices 62301=2^h) :
    (run arenaAssignments s).indices 73102=arena := by
 simp [arenaAssignments,run,applyAssignment,value,destination,hg.space_eq,ha,hN,Nat.mul_comm]

theorem fold_ready (hRoot arenaRoot aRoot bRoot h arena S q source : ℕ) (s : MachineState)
    (hg : Globals hRoot arenaRoot aRoot bRoot s) (hn : NodeData h arena S s)
    (hq : s.indices 1=q) (hs : s.indices 73800=source) :
    let u:=run foldAssignments s
    u.indices 73106=q ∧ u.indices 67000=1 ∧ u.indices 67001=coefficientDim h ∧
      u.indices 67002=source ∧ u.indices 67003=arena+20*2^h+2*q*coefficientDim h := by
 simp [foldAssignments,run,applyAssignment,value,destination,hg.zero_eq,hg.one_eq,hg.two_eq,
  hn.shape.dim_eq,hn.shape.products_eq,hq,hs] <;> ring

def PhaseAssignments (xs : List Assignment) : Prop :=
 xs=baseAssignments ∨ (∃a b,xs=packAssignments a b) ∨ (∃a,xs=fftAssignments a) ∨
 (∃a,xs=copyAssignments a) ∨ xs=counterAssignments ∨ xs=descendAssignments ∨
 xs=decoderAssignments ∨ xs=restoreAssignments ∨ xs=exponentAssignments ∨
 xs=arenaAssignments ∨ xs=foldAssignments ∨ xs=returnAssignments

theorem phase_destinations (xs : List Assignment) (hx : PhaseAssignments xs) :
    ∀x∈xs,destination x<74000 ∧ (destination x<73000 ∨ 73100 ≤ destination x) := by
 rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp [baseAssignments,packAssignments,fftAssignments,copyAssignments,counterAssignments,
   descendAssignments,decoderAssignments,restoreAssignments,exponentAssignments,arenaAssignments,
   foldAssignments,returnAssignments,destination]

theorem phase_global_frame (xs : List Assignment) (hx : PhaseAssignments xs)
    (s : MachineState) (i : ℕ) (hil : 73000 ≤ i) (hir : i<73100) :
    (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro x hmem
 have hd:=phase_destinations xs hx x hmem
 omega

theorem phase_high_frame (xs : List Assignment) (hx : PhaseAssignments xs)
    (s : MachineState) (i : ℕ) (hi : 74000 ≤ i) :
    (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro x hmem
 have hd:=phase_destinations xs hx x hmem
 omega

end NLAQuotientProductDFSCached
