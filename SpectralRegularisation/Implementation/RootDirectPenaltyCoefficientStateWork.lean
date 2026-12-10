module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientDataWork

@[expose] public section

/-! Pure snapshots for the approved fixed code. These are not execution
oracles: every stage equation is separately checked against execute/step.
The loop proof follows the attributed remaining-count induction of the
checked RootPhaseNatPowerWork and VectorSquaredSumLoopWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

def updates {α : Type} (f : ℕ → α) (xs : List (ℕ × α)) : ℕ → α :=
  xs.foldl (fun g kv=>Function.update g kv.1 kv.2) f

def snapshot (s : MachineState) (pc : ℕ) (ns : List (ℕ × ℕ)) (rs : List (ℕ × ℝ)) : MachineState :=
  {s with pc:=pc,indices:=updates s.indices ns,registers:=updates s.registers rs}

def natPrepared (s : MachineState) : MachineState := snapshot s 6
  [(118010,0),(118011,1),(118012,2),(118020,s.indices 118000),
   (118021,s.indices 118001),(118023,0)] []

def nuPrepared (s : MachineState) : MachineState := snapshot s 14 []
  [(118000,(s.indices 0:ℝ)),(118001,(s.indices 91010:ℝ)),
   (118002,s.registers 90000*s.registers 90000),
   (118003,(s.indices 0:ℝ)*(s.indices 0:ℝ)),(118004,16777216),
   (118005,16777216*((s.indices 0:ℝ)*(s.indices 0:ℝ))*(s.indices 91010:ℝ)/
      (s.registers 90000*s.registers 90000))]

def sumPrepared (s : MachineState) : MachineState := snapshot s 19 []
  [(118007,2),(118006,(s.registers 118005*2)*s.registers 106180),
   (118010,0),(118011,0)]

def prepared (s : MachineState) : MachineState := sumPrepared (nuPrepared (natPrepared s))

def rowStarted (s : MachineState) : MachineState := snapshot s 28
  [(118021,s.indices 118021+2),(118022,s.indices 118002),(118024,0)]
  [(118014,s.memory (s.indices 118021)),(118015,s.memory (s.indices 118021+1)),
   (118012,0),(118013,0)]

def innerRead (s : MachineState) : MachineState := snapshot s 37
  [(118020,s.indices 118020+2),(118022,s.indices 118022+2)]
  [(118016,s.memory (s.indices 118020)),(118017,s.memory (s.indices 118020+1)),
   (118018,s.memory (s.indices 118022)),(118019,s.memory (s.indices 118022+1))]

def innerArithmetic (s : MachineState) : MachineState := snapshot s 45 []
  [(118020,s.registers 118016*s.registers 118018+s.registers 118017*s.registers 118019),
   (118021,s.registers 118017*s.registers 118019),
   (118022,s.registers 118016*s.registers 118019-s.registers 118017*s.registers 118018),
   (118023,s.registers 118017*s.registers 118018),
   (118012,s.registers 118012+(s.registers 118016*s.registers 118018+s.registers 118017*s.registers 118019)),
   (118013,s.registers 118013+(s.registers 118016*s.registers 118019-s.registers 118017*s.registers 118018))]

def innerNext (s : MachineState) : MachineState := snapshot (innerArithmetic (innerRead s)) 28
  [(118024,s.indices 118024+1)] []

def rowNext (s : MachineState) : MachineState := snapshot s 19 [(118023,s.indices 118023+1)]
  [(118020,s.registers 118014*s.registers 118012-s.registers 118015*s.registers 118013),
   (118021,s.registers 118015*s.registers 118013),
   (118022,s.registers 118014*s.registers 118013+s.registers 118015*s.registers 118012),
   (118023,s.registers 118015*s.registers 118012),
   (118010,s.registers 118010+(s.registers 118014*s.registers 118012-s.registers 118015*s.registers 118013)),
   (118011,s.registers 118011+(s.registers 118014*s.registers 118013+s.registers 118015*s.registers 118012))]

def finished (s : MachineState) : MachineState := snapshot s 57 []
  [(118190,s.registers 118006*s.registers 118010),(118191,s.registers 118006*s.registers 118011)]

def outerValue (s : MachineState) : ℂ := ⟨s.registers 118010,s.registers 118011⟩
def innerValue (s : MachineState) : ℂ := ⟨s.registers 118012,s.registers 118013⟩
def columnValue (s : MachineState) : ℂ := ⟨s.registers 118014,s.registers 118015⟩

def rowTerm (s : MachineState) (i j : ℕ) : ℂ :=
  star (readComplex s.memory (s.indices 118000) (i*order s+j))*
    readComplex s.memory (s.indices 118002) j
def innerSum (s : MachineState) (i j : ℕ) : ℂ := ∑ a∈Finset.range j,rowTerm s i a
def outerSum (s : MachineState) (i : ℕ) : ℂ :=
  ∑ a∈Finset.range i,readComplex s.memory (s.indices 118001) a*innerSum s a (order s)

structure Frame (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  indices : ∀ i : ℕ,(i<118003 ∨ 118200 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i : ℕ,(i<118000 ∨ 118200 ≤ i) → final.registers i=initial.registers i

theorem updates_outside {α : Type} (f : ℕ → α) (xs : List (ℕ × α)) (i : ℕ)
    (h : ∀ kv∈xs,i≠kv.1) : updates f xs i=f i := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change updates (Function.update f x.1 x.2) xs i=f i
    rw [ih _ (fun kv hk=>h kv (by simp [hk]))]
    exact Function.update_of_ne (h x (by simp)) _ _

theorem snapshot_frame (s : MachineState) (pc : ℕ) (ns : List (ℕ × ℕ)) (rs : List (ℕ × ℝ))
    (hn : ∀ kv∈ns,118003 ≤ kv.1 ∧ kv.1<118200)
    (hr : ∀ kv∈rs,118000 ≤ kv.1 ∧ kv.1<118200) : Frame s (snapshot s pc ns rs) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    exact updates_outside _ _ _ (by intro kv hk;have:=hn kv hk;omega)
  · intro i hi
    exact updates_outside _ _ _ (by intro kv hk;have:=hr kv hk;omega)

theorem Frame.trans {a b c : MachineState} (h : Frame a b) (g : Frame b c) : Frame a c :=
  ⟨g.memory.trans h.memory,fun i hi=>(g.indices i hi).trans (h.indices i hi),
   fun i hi=>(g.registers i hi).trans (h.registers i hi)⟩

theorem innerSum_zero (s : MachineState) (i : ℕ) : innerSum s i 0=0 := by simp [innerSum]
theorem innerSum_succ (s : MachineState) (i j : ℕ) :
    innerSum s i (j+1)=innerSum s i j+rowTerm s i j := by simp [innerSum,Finset.sum_range_succ]
theorem outerSum_zero (s : MachineState) : outerSum s 0=0 := by simp [outerSum]
theorem outerSum_succ (s : MachineState) (i : ℕ) : outerSum s (i+1)=outerSum s i+
    readComplex s.memory (s.indices 118001) i*innerSum s i (order s) := by
  simp [outerSum,Finset.sum_range_succ]

end NLARootDirectPenaltyCoefficient
end
