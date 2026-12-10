module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontProgramWork

@[expose] public section

/-! Charged metadata stages of the ordinary-input HGCD frontend. These
lemmas execute the actual natural-index instructions; coefficient copying,
degree discovery and the complete frontend are proved separately. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdRawFrontSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialHalfGcdRawFrontProgram

theorem setup_execution (radix b next : ℕ) (args : List Assignment)
    (hb : b < 10) (hBlock : block radix b = call radix b next (program args))
    (s : MachineState) (hpc : s.pc = address radix b) :
    execute (frontendProgram radix) (args.length+1) s = some (prepared radix b next args s) := by
  obtain ⟨he,hh,_⟩ := program_correct args {s with pc := 0} rfl
  exact execute_call radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_pc (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).pc = address radix next := rfl

theorem prepared_memory (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).memory = s.memory := by
  exact run_memory args {s with pc := 0}

theorem prepared_registers (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).registers = s.registers := by
  exact run_reals args {s with pc := 0}

theorem prepared_index (radix b next : ℕ) (args : List Assignment) (s : MachineState)
    (i : ℕ) (hi : ∀ a ∈ args, i ≠ destination a) :
    (prepared radix b next args s).indices i = s.indices i := by
  exact run_index_outside args {s with pc := 0} i hi

theorem initial_values (s : MachineState) :
    let v := run initialAssignments s
    v.indices 2000 = s.indices 2000 ∧ v.indices 2001 = s.indices 2001 ∧
    v.indices 2002 = s.indices 2002 ∧ v.indices 2003 = s.indices 2003 ∧
    v.indices 2004 = s.indices 2004 ∧ v.indices 2005 = 0 ∧
    v.indices 2006 = 1 ∧ v.indices 2007 = 2 ∧
    v.indices 2008 = s.indices 2000+s.indices 2001 ∧
    v.indices 2009 = 2*s.indices 2000 ∧
    v.indices 2010 = 2*(s.indices 2000+s.indices 2001) ∧
    v.indices 2011 = s.indices 2004+2*s.indices 2000 ∧
    v.indices 0 = s.indices 2000 ∧ v.indices 1 = s.indices 2000 ∧
    v.indices 16 = s.indices 2002 ∧ v.indices 17 = s.indices 2004 := by
  simp [initialAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem secondCopy_values (s : MachineState) (hz : s.indices 2005 = 0) :
    let v := run secondCopyAssignments s
    v.indices 0 = s.indices 2001 ∧ v.indices 1 = s.indices 2001 ∧
    v.indices 16 = s.indices 2003 ∧ v.indices 17 = s.indices 2011 := by
  simp [secondCopyAssignments,run,applyAssignment,value,destination,hz]

theorem node_values (s : MachineState) (hz : s.indices 2005 = 0) :
    let v := run nodeAssignments s
    v.indices 1500 = s.indices 2000 ∧ v.indices 1501 = s.indices 2001 ∧
    v.indices 1502 = 0 ∧ v.indices 1503 = s.indices 2009 ∧
    v.indices 1600 = s.indices 2004 ∧ v.indices 1601 = s.indices 2010 ∧
    v.indices 1590 = 0 := by
  simp [nodeAssignments,run,applyAssignment,value,destination,hz]

theorem allocation_values (radix : ℕ) (s : MachineState) (hz : s.indices 2005 = 0) :
    let v := run (allocationAssignments radix) s
    v.indices 1500 = s.indices 1500 ∧ v.indices 1501 = s.indices 1501 ∧
    v.indices 2012 = 10000*(radix+1) ∧ v.indices 2013 = (s.indices 1500)^2 ∧
    v.indices 2014 = (10000*(radix+1))*(s.indices 1500)^2 ∧
    v.indices 2015 = s.indices 2010+(10000*(radix+1))*(s.indices 1500)^2 ∧
    v.indices 1605 = s.indices 2004+(s.indices 2010+(10000*(radix+1))*(s.indices 1500)^2) ∧
    v.indices 2016 = s.indices 1500 ∧ v.indices 2017 = s.indices 1501 ∧
    v.indices 2018 = 39 ∧ v.indices 2019 = 39*s.indices 1500 ∧
    v.indices 2020 = s.indices 2004+(s.indices 2010+(10000*(radix+1))*(s.indices 1500)^2)+39*s.indices 1500 ∧
    v.indices 1590 = 0 := by
  simp [allocationAssignments,run,applyAssignment,value,destination,hz,pow_two]

theorem finish_values (s : MachineState) (hz : s.indices 2005 = 0) :
    let v := run finishAssignments s
    v.indices 0 = s.indices 1609 ∧ v.indices 15 = s.indices 1600+s.indices 1608 ∧
    v.indices 16 = s.indices 1620 ∧ v.indices 17 = s.indices 2020 ∧
    v.indices 18 = s.indices 2016 ∧ v.indices 19 = s.indices 2017 := by
  simp [finishAssignments,run,applyAssignment,value,destination,hz]

theorem setup_high_frame (radix b next : ℕ) (args : List Assignment) (s : MachineState)
    (hargs : args = initialAssignments ∨ args = secondCopyAssignments ∨ args = nodeAssignments ∨
      args = allocationAssignments radix ∨ args = finishAssignments)
    (i : ℕ) (hi : 2050 ≤ i) :
    (prepared radix b next args s).indices i = s.indices i := by
  apply prepared_index
  rcases hargs with h|h|h|h|h <;> subst args <;>
    simp [initialAssignments,secondCopyAssignments,nodeAssignments,allocationAssignments,
      finishAssignments,destination] <;> omega

end NLAPolynomialHalfGcdRawFrontSetup
end
