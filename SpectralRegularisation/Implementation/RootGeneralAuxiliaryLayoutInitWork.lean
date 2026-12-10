module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryLayoutWork

@[expose] public section

/-! The layout is computed from the actual post-adoption registers. Its
instruction count is fixed. No address depends on a mathematical eigenvalue,
basis, inverse, or on a caller supplying the newly produced scratch tables. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct

def initCode : List Assignment := [
  .literal 128090 0,
  .add 128000 0 128090,
  .add 128001 1 128090,
  .add 128002 113703 128090,
  .add 128003 113707 128090,
  .add 128004 113704 128090,
  .add 128005 125022 128090,
  .add 128006 31 128090,
  .literal 128007 1,
  .literal 128008 2,
  .mul 128009 128008 128000,
  .mul 128010 128009 128001,
  .mul 128011 128009 128000,
  .add 128013 128006 128009,
  .add 128014 128013 128009,
  .add 128015 128014 128009,
  .add 128016 128015 128010,
  .add 128017 128016 128011,
  .add 128018 128017 128011,
  .add 128019 128018 128011,
  .add 128020 128019 128011,
  .add 128021 128020 128011]

theorem init_frame (s : MachineState) (i : ℕ) (hi : i < 128000 ∨ 128091 ≤ i) :
    (run initCode s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  have bounds : ∀ a ∈ initCode, 128000 ≤ destination a ∧ destination a ≤ 128090 := by decide
  have bound:=bounds e he
  omega

theorem layout_ready (s : MachineState) : Book (memoryLayout s) (run initCode s) := by
  let t:=(run initCode s).indices
  let g:=memoryLayout s
  have eqs:=NLANaturalIndexSSA.run_equations initCode (by decide) s
  have zero : t 128090=0 := eqs (.literal 128090 0) (by decide)
  have cp (i k : ℕ) (hk : k < 128000) (ha : Assignment.add i k 128090 ∈ initCode) :
      t i=s.indices k := by
    have he:=eqs _ ha
    change t i=t k+t 128090 at he
    rw [zero,Nat.add_zero] at he
    exact he.trans (init_frame s k (Or.inl hk))
  have s0 : t 128000=g.n := cp _ 0 (by decide) (by decide)
  have s1 : t 128001=g.r := cp _ 1 (by decide) (by decide)
  have s2 : t 128002=g.lambda := cp _ 113703 (by decide) (by decide)
  have s3 : t 128003=g.query := cp _ 113707 (by decide) (by decide)
  have s4 : t 128004=g.qptr := cp _ 113704 (by decide) (by decide)
  have s5 : t 128005=g.gen := cp _ 125022 (by decide) (by decide)
  have s6 : t 128006=g.front := cp _ 31 (by decide) (by decide)
  have s7 : t 128007=1 := eqs (.literal 128007 1) (by decide)
  have s8 : t 128008=2 := eqs (.literal 128008 2) (by decide)
  have s9 : t 128009=2*g.n := by
    have he:=eqs (.mul 128009 128008 128000) (by decide)
    change t 128009=t 128008*t 128000 at he
    rw [s8,s0] at he
    exact he
  have s10 : t 128010=2*g.n*g.r := by
    have he:=eqs (.mul 128010 128009 128001) (by decide)
    change t 128010=t 128009*t 128001 at he
    rw [s9,s1] at he
    exact he
  have s11 : t 128011=2*g.n*g.n := by
    have he:=eqs (.mul 128011 128009 128000) (by decide)
    change t 128011=t 128009*t 128000 at he
    rw [s9,s0] at he
    exact he
  have s13 : t 128013=g.right := by
    have he:=eqs (.add 128013 128006 128009) (by decide)
    change t 128013=t 128006+t 128009 at he
    rw [s6,s9] at he
    exact he
  have s14 : t 128014=g.ones := by
    have he:=eqs (.add 128014 128013 128009) (by decide)
    change t 128014=t 128013+t 128009 at he
    rw [s13,s9] at he
    exact he
  have s15 : t 128015=g.negative := by
    have he:=eqs (.add 128015 128014 128009) (by decide)
    change t 128015=t 128014+t 128009 at he
    rw [s14,s9] at he
    exact he
  have s16 : t 128016=g.identity := by
    have he:=eqs (.add 128016 128015 128010) (by decide)
    change t 128016=t 128015+t 128010 at he
    rw [s15,s10] at he
    exact he
  have s17 : t 128017=g.spare := by
    have he:=eqs (.add 128017 128016 128011) (by decide)
    change t 128017=t 128016+t 128011 at he
    rw [s16,s11] at he
    exact he
  have s18 : t 128018=g.cauchy := by
    have he:=eqs (.add 128018 128017 128011) (by decide)
    change t 128018=t 128017+t 128011 at he
    rw [s17,s11] at he
    exact he
  have s19 : t 128019=g.coordinates := by
    have he:=eqs (.add 128019 128018 128011) (by decide)
    change t 128019=t 128018+t 128011 at he
    rw [s18,s11] at he
    exact he
  have s20 : t 128020=g.auxiliary := by
    have he:=eqs (.add 128020 128019 128011) (by decide)
    change t 128020=t 128019+t 128011 at he
    rw [s19,s11] at he
    exact he
  have s21 : t 128021=g.endPtr := by
    have he:=eqs (.add 128021 128020 128011) (by decide)
    change t 128021=t 128020+t 128011 at he
    rw [s20,s11] at he
    exact he
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s13,s14,s15,s16,s17,s18,s19,s20,s21⟩

theorem layout_start (s : MachineState) (hp : s.pc=0) :
    ∃ f, execute (NLANaturalIndexCode.program initCode) 22 s=some f ∧
      Halted (NLANaturalIndexCode.program initCode) f ∧ Book (memoryLayout s) f ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀ i, i < 128000 ∨ 128091 ≤ i → f.indices i=s.indices i) := by
  obtain ⟨ex,hh,_⟩:=NLANaturalIndexCode.program_correct initCode s hp
  exact ⟨_,ex,hh,layout_ready s,run_memory _ _,run_reals _ _,init_frame s⟩

end NLARootGeneralAuxiliaryLayout
end
