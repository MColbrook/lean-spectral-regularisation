module

/- Charged setup and immutable metadata for the two reused fixed-divisor
   loops. Input degree is ordinary index0; no quotient certificate is input. -/
public import SpectralRegularisation.Implementation.RootSplitParameterProgramWork
public import SpectralRegularisation.Implementation.RootSplitNumericsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSplitParameterSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSplitParameterProgram NLARootSplitNumerics

def prepared (b : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  returned b (run args {s with pc:=0})

structure Cache (m : ℕ) (s : MachineState) : Prop where
  degree : s.indices 4400=m
  zero : s.indices 4407=0
  one : s.indices 4406=1
  three : s.indices 4408=3
  offset : s.indices 4410=49

structure MiddleCache (m : ℕ) (s : MachineState) : Prop extends Cache m s where
  order : s.indices 4403=derivativeOrder m
  childDegree : s.indices 4404=derivativeDegree m
  dilation_eq : s.indices 4405=dilation m

theorem setup_call (b : ℕ) (args : List Assignment) (hb : b<5)
    (hBlock : block b=call b (program args)) (s : MachineState) (hpc : s.pc=address b) :
    execute parameterProgram (args.length+1) s=some (prepared b args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc:=0} rfl
  exact execute_call b (program args) hb hBlock s (run args {s with pc:=0}) hpc args.length he hh

theorem prepared_memory (b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared b args s).memory=s.memory := run_memory args {s with pc:=0}

theorem prepared_registers (b : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared b args s).registers=s.registers := run_reals args {s with pc:=0}

theorem prepared_index (b : ℕ) (args : List Assignment) (s : MachineState) (i : ℕ)
    (hOut : ∀ a∈args, i≠destination a) : (prepared b args s).indices i=s.indices i :=
  run_index_outside args {s with pc:=0} i hOut

theorem prepared_high (b : ℕ) (args : List Assignment) (s : MachineState)
    (hBound : ∀ a∈args, destination a<4420) :
    ∀ i, 4420 ≤ i → (prepared b args s).indices i=s.indices i := by
  intro i hi
  apply prepared_index
  intro a ha
  have h := hBound a ha
  omega

theorem Cache.transfer (m : ℕ) {s t : MachineState} (h : Cache m s)
    (hFrame : ∀ i, 4400 ≤ i → t.indices i=s.indices i) : Cache m t :=
  ⟨(hFrame 4400 (by decide)).trans h.degree,(hFrame 4407 (by decide)).trans h.zero,
    (hFrame 4406 (by decide)).trans h.one,(hFrame 4408 (by decide)).trans h.three,
    (hFrame 4410 (by decide)).trans h.offset⟩

theorem MiddleCache.transfer (m : ℕ) {s t : MachineState} (h : MiddleCache m s)
    (hFrame : ∀ i, 4400 ≤ i → t.indices i=s.indices i) : MiddleCache m t :=
  ⟨h.toCache.transfer m hFrame,(hFrame 4403 (by decide)).trans h.order,
    (hFrame 4404 (by decide)).trans h.childDegree,(hFrame 4405 (by decide)).trans h.dilation_eq⟩

theorem setup_values (m : ℕ) (s : MachineState) (hM : s.indices 0=m) :
    Cache m (prepared 0 setupAssignments s) ∧ (prepared 0 setupAssignments s).indices 64=17*m := by
  constructor
  · constructor <;> simp [prepared,returned,setupAssignments,run,applyAssignment,destination,value,hM]
  · simp [prepared,returned,setupAssignments,run,applyAssignment,destination,value,hM,Nat.mul_comm]

theorem middle_values (m : ℕ) (s : MachineState) (h : Cache m s)
    (hOrder : s.indices 66=derivativeOrder m) :
    MiddleCache m (prepared 2 middleAssignments s) ∧
      (prepared 2 middleAssignments s).indices 64=m+49 := by
  constructor
  · constructor
    · constructor <;> simp [prepared,returned,middleAssignments,run,applyAssignment,destination,value,
        h.degree,h.zero,h.one,h.three,h.offset]
    all_goals simp [prepared,returned,middleAssignments,run,applyAssignment,destination,value,
      h.degree,h.zero,hOrder,h.three,derivativeDegree,dilation]
  · simp [prepared,returned,middleAssignments,run,applyAssignment,destination,value,h.degree,h.offset]

theorem return_values (m : ℕ) (s : MachineState) (h : MiddleCache m s)
    (hCount : s.indices 66=lowerCount m) :
    (prepared 4 returnAssignments s).indices 0=m+1 ∧
      (prepared 4 returnAssignments s).indices 1=derivativeOrder m ∧
      (prepared 4 returnAssignments s).indices 4400=m ∧
      (prepared 4 returnAssignments s).indices 4401=lowerCount m ∧
      (prepared 4 returnAssignments s).indices 4402=upperCount m ∧
      (prepared 4 returnAssignments s).indices 4403=derivativeOrder m ∧
      (prepared 4 returnAssignments s).indices 4404=derivativeDegree m ∧
      (prepared 4 returnAssignments s).indices 4405=dilation m := by
  simp [prepared,returned,returnAssignments,run,applyAssignment,destination,value,
    h.degree,h.zero,h.one,h.order,h.childDegree,h.dilation_eq,hCount,upperCount]

end NLARootSplitParameterSetup
end
