module

/- Attributed source port of PolynomialMatrixCoefficientDataWork; original pinned source SHA256 de875f64a8b464a9e409023c5571db5f5c60a65051d3acee2cbb356fa6372322. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialMatrixCoefficientProgram

def samples (N : ℕ) : ℕ := 2*N+1
def tableWords (k N : ℕ) : ℕ := 2*((k*k)*samples N)
def leftBase (B k N : ℕ) : ℕ := B
def rightBase (B k N : ℕ) : ℕ := leftBase B k N+tableWords k N
def productBase (B k N : ℕ) : ℕ := rightBase B k N+tableWords k N
def coefficientBase (B k N : ℕ) : ℕ := productBase B k N+tableWords k N
def nodeBase (B k N : ℕ) : ℕ := coefficientBase B k N+tableWords k N+2*samples N
def scalarArena (B k N : ℕ) : ℕ := nodeBase B k N+2*samples N

/-- A finite mathematical upper frame, not a supplied or computed oracle.
The program computes all live table bases using only the assignments above. -/
def endAddress (K q R B k N : ℕ) : ℕ :=
  max (scalarArena B k N)
    (max (NLAFFTClientIntegerNodeMultipoint.endAddress K N (samples N) (scalarArena B k N))
      (max (NLAPolynomialMatrixPointLayout.endAddress q R (productBase B k N) k (samples N))
        (NLAFFTClientPolynomialArrayInterpolationData.endAddress K (coefficientBase B k N) (k*k) (samples N))))

structure Cached (k N a b B : ℕ) (s : MachineState) : Prop where
  order : s.indices 10000=k
  coefficientCount : s.indices 10001=N
  leftCoefficientBase : s.indices 10002=a
  rightCoefficientBase : s.indices 10003=b
  start : s.indices 10004=B
  cells : s.indices 10005=k*k
  points : s.indices 10006=samples N
  leftValues : s.indices 10007=leftBase B k N
  rightValues : s.indices 10008=rightBase B k N
  products : s.indices 10009=productBase B k N
  output : s.indices 10010=coefficientBase B k N
  nodes : s.indices 10011=nodeBase B k N
  arena : s.indices 10012=scalarArena B k N
  zero : s.indices 10013=0
  one : s.indices 10014=1
  two : s.indices 10015=2
  words : s.indices 10016=tableWords k N

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (k N a b B : ℕ) (s : MachineState)
    (hk : s.indices 0=k) (hN : s.indices 1=N) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (hB : s.indices 17=B) :
    Cached k N a b B (run setupAssignments s) := by
  let t := run setupAssignments s
  have eqn := NLANaturalIndexSSA.run_equations setupAssignments setup_safe s
  have addEq (d l r : ℕ) (h : Assignment.add d l r ∈ setupAssignments) :
      t.indices d=t.indices l+t.indices r := eqn (.add d l r) h
  have mulEq (d l r : ℕ) (h : Assignment.mul d l r ∈ setupAssignments) :
      t.indices d=t.indices l*t.indices r := eqn (.mul d l r) h
  have keep (i : ℕ) (hi : i<10000) : t.indices i=s.indices i := by
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega
  have hz : t.indices 10013=0 := eqn (.literal 10013 0) (by simp [setupAssignments])
  have h1 : t.indices 10014=1 := eqn (.literal 10014 1) (by simp [setupAssignments])
  have h2 : t.indices 10015=2 := eqn (.literal 10015 2) (by simp [setupAssignments])
  have hk' : t.indices 10000=k := by
    simpa only [keep 0 (by omega),hk,hz,Nat.add_zero] using addEq 10000 0 10013 (by simp [setupAssignments])
  have hN' : t.indices 10001=N := by
    simpa only [keep 1 (by omega),hN,hz,Nat.add_zero] using addEq 10001 1 10013 (by simp [setupAssignments])
  have ha' : t.indices 10002=a := by
    simpa only [keep 15 (by omega),ha,hz,Nat.add_zero] using addEq 10002 15 10013 (by simp [setupAssignments])
  have hb' : t.indices 10003=b := by
    simpa only [keep 16 (by omega),hb,hz,Nat.add_zero] using addEq 10003 16 10013 (by simp [setupAssignments])
  have hB' : t.indices 10004=B := by
    simpa only [keep 17 (by omega),hB,hz,Nat.add_zero] using addEq 10004 17 10013 (by simp [setupAssignments])
  have hCells : t.indices 10005=k*k := by
    simpa only [hk'] using mulEq 10005 10000 10000 (by simp [setupAssignments])
  have hTwice : t.indices 10018=2*N := by
    simpa only [h2,hN'] using mulEq 10018 10015 10001 (by simp [setupAssignments])
  have hPoints : t.indices 10006=samples N := by
    simpa only [hTwice,h1,samples] using addEq 10006 10018 10014 (by simp [setupAssignments])
  have hCellPoints : t.indices 10019=(k*k)*samples N := by
    simpa only [hCells,hPoints] using mulEq 10019 10005 10006 (by simp [setupAssignments])
  have hWords : t.indices 10016=tableWords k N := by
    simpa only [h2,hCellPoints,tableWords] using mulEq 10016 10015 10019 (by simp [setupAssignments])
  have hLeft : t.indices 10007=leftBase B k N := by
    simpa only [hB',hz,Nat.add_zero,leftBase] using addEq 10007 10004 10013 (by simp [setupAssignments])
  have hRight : t.indices 10008=rightBase B k N := by
    simpa only [hLeft,hWords,rightBase] using addEq 10008 10007 10016 (by simp [setupAssignments])
  have hProduct : t.indices 10009=productBase B k N := by
    simpa only [hRight,hWords,productBase] using addEq 10009 10008 10016 (by simp [setupAssignments])
  have hOutput : t.indices 10010=coefficientBase B k N := by
    simpa only [hProduct,hWords,coefficientBase] using addEq 10010 10009 10016 (by simp [setupAssignments])
  have hOutputEnd : t.indices 10021=coefficientBase B k N+tableWords k N := by
    simpa only [hOutput,hWords] using addEq 10021 10010 10016 (by simp [setupAssignments])
  have hNodeWords : t.indices 10020=2*samples N := by
    simpa only [h2,hPoints] using mulEq 10020 10015 10006 (by simp [setupAssignments])
  have hNodes : t.indices 10011=nodeBase B k N := by
    simpa only [hOutputEnd,hNodeWords,nodeBase] using addEq 10011 10021 10020 (by simp [setupAssignments])
  have hArena : t.indices 10012=scalarArena B k N := by
    simpa only [hNodes,hNodeWords,scalarArena] using addEq 10012 10011 10020 (by simp [setupAssignments])
  exact ⟨hk',hN',ha',hb',hB',hCells,hPoints,hLeft,hRight,hProduct,hOutput,hNodes,hArena,hz,h1,h2,hWords⟩

theorem cached_transfer (k N a b B : ℕ) (s t : MachineState) (hc : Cached k N a b B s)
    (hi : ∀ i, 10000 ≤ i → t.indices i=s.indices i) : Cached k N a b B t := by
  rcases hc with ⟨hk,hN,ha,hb,hB,hCells,hPoints,hLeft,hRight,hProduct,hOutput,hNodes,hArena,h0,h1,h2,hWords⟩
  constructor <;> first | exact (hi _ (by omega)).trans (by assumption)

theorem table_boundaries (B k N : ℕ) :
    leftBase B k N+2*(k*k)*samples N=rightBase B k N ∧
    rightBase B k N+2*(k*k)*samples N=productBase B k N ∧
    productBase B k N+2*(k*k)*samples N=coefficientBase B k N := by
  simp [rightBase,productBase,coefficientBase,tableWords,Nat.mul_assoc]

theorem table_bases_ge (B k N : ℕ) :
    B ≤ leftBase B k N ∧ B ≤ rightBase B k N ∧ B ≤ productBase B k N ∧
    B ≤ coefficientBase B k N ∧ B ≤ nodeBase B k N ∧ B ≤ scalarArena B k N := by
  simp only [leftBase,rightBase,productBase,coefficientBase,nodeBase,scalarArena]
  omega

theorem coefficient_end_before_nodes (B k N : ℕ) :
    coefficientBase B k N+2*(k*k)*samples N ≤ nodeBase B k N := by
  simp only [nodeBase,tableWords,Nat.mul_assoc]
  omega

end NLAFFTClientPolynomialMatrixCoefficientData
