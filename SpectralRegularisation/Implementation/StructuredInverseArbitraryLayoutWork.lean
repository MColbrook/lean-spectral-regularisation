module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseArbitraryProgram

theorem Inputs.transfer (n w a u v nodes output : ℕ) {s t : MachineState}
    (h : Inputs n w a u v nodes output s) (hi : ∀ i, 6900 ≤ i → t.indices i=s.indices i) :
    Inputs n w a u v nodes output t :=
  ⟨(hi 6900 (by decide)).trans h.order,(hi 6901 (by decide)).trans h.width,
    (hi 6902 (by decide)).trans h.matrix_eq,(hi 6903 (by decide)).trans h.left_eq,
    (hi 6904 (by decide)).trans h.right_eq,(hi 6905 (by decide)).trans h.nodes_eq,
    (hi 6906 (by decide)).trans h.output_eq⟩

theorem Caches.transfer (n N w level a u v nodes output : ℕ) {s t : MachineState}
    (h : Caches n N w level a u v nodes output s) (hi : ∀ i, 6900 ≤ i → t.indices i=s.indices i) :
    Caches n N w level a u v nodes output t :=
  ⟨Inputs.transfer n w a u v nodes output h.toInputs hi,
    (hi 6910 (by decide)).trans h.capacity,(hi 6911 (by decide)).trans h.height,
    (hi 6912 (by decide)).trans h.cursor,(hi 6913 (by decide)).trans h.base_eq,
    (hi 6990 (by decide)).trans h.zero⟩

theorem initial_values (n w a u v nodes output : ℕ) (s : MachineState)
    (h : Inputs n w a u v nodes output s) :
    let t := run initialArguments {s with pc:=0}
    t.indices 1004=n ∧ t.indices 6990=0 ∧ Inputs n w a u v nodes output t := by
  refine ⟨?_,?_,?_⟩
  · simp [initialArguments,run,applyAssignment,value,destination,h.order]
  · simp [initialArguments,run,applyAssignment,value,destination]
  · constructor
    all_goals simp [initialArguments,run,applyAssignment,value,destination,h.order,h.width,
      h.matrix_eq,h.left_eq,h.right_eq,h.nodes_eq,h.output_eq]

theorem initial_high_frame (s : MachineState) (i : ℕ) (hi : 7000 ≤ i) :
    (run initialArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [initialArguments,destination]
  omega

theorem layout_frame (s : MachineState) (i : ℕ) (hi : i < 6910 ∨ 6956 < i) :
    (run layoutArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [layoutArguments,destination]
  omega

theorem layout_values (n N w level a u v nodes output : ℕ) (s : MachineState)
    (h : Inputs n w a u v nodes output s) (hN : s.indices 64=N)
    (hLevel : s.indices 1051=level) (hZero : s.indices 6990=0) :
    Caches n N w level a u v nodes output (run layoutArguments {s with pc:=0}) := by
  let t := run layoutArguments {s with pc:=0}
  have hEq (a : Assignment) (ha : a∈layoutArguments) : t.indices (destination a)=value a t.indices :=
    NLANaturalIndexSSA.run_equations layoutArguments layout_safe {s with pc:=0} a ha
  have h0 : t.indices 6910=t.indices 64+t.indices 6990 := hEq (.add 6910 64 6990) (by simp [layoutArguments])
  have h1 : t.indices 6911=t.indices 1051+t.indices 6990 := hEq (.add 6911 1051 6990) (by simp [layoutArguments])
  have h2 : t.indices 6940=2 := hEq (.literal 6940 2) (by simp [layoutArguments])
  have h3 : t.indices 6941=3 := hEq (.literal 6941 3) (by simp [layoutArguments])
  have h4 : t.indices 6942=t.indices 6900*t.indices 6900 := hEq (.mul 6942 6900 6900) (by simp [layoutArguments])
  have h5 : t.indices 6943=t.indices 6942*t.indices 6940 := hEq (.mul 6943 6942 6940) (by simp [layoutArguments])
  have h6 : t.indices 6944=t.indices 6900*t.indices 6901 := hEq (.mul 6944 6900 6901) (by simp [layoutArguments])
  have h7 : t.indices 6945=t.indices 6944*t.indices 6940 := hEq (.mul 6945 6944 6940) (by simp [layoutArguments])
  have h8 : t.indices 6946=t.indices 6902+t.indices 6943 := hEq (.add 6946 6902 6943) (by simp [layoutArguments])
  have h9 : t.indices 6947=t.indices 6903+t.indices 6945 := hEq (.add 6947 6903 6945) (by simp [layoutArguments])
  have h10 : t.indices 6948=t.indices 6904+t.indices 6945 := hEq (.add 6948 6904 6945) (by simp [layoutArguments])
  have h11 : t.indices 6950=t.indices 6940*t.indices 6900 := hEq (.mul 6950 6940 6900) (by simp [layoutArguments])
  have h12 : t.indices 6951=t.indices 6905+t.indices 6950 := hEq (.add 6951 6905 6950) (by simp [layoutArguments])
  have h13 : t.indices 6952=t.indices 6906+t.indices 6943 := hEq (.add 6952 6906 6943) (by simp [layoutArguments])
  have h14 : t.indices 6953=t.indices 6946+t.indices 6947 := hEq (.add 6953 6946 6947) (by simp [layoutArguments])
  have h15 : t.indices 6954=t.indices 6948+t.indices 6951 := hEq (.add 6954 6948 6951) (by simp [layoutArguments])
  have h16 : t.indices 6955=t.indices 6953+t.indices 6954 := hEq (.add 6955 6953 6954) (by simp [layoutArguments])
  have h17 : t.indices 6912=t.indices 6955+t.indices 6952 := hEq (.add 6912 6955 6952) (by simp [layoutArguments])
  have h18 : t.indices 6956=t.indices 6941*t.indices 6911 := hEq (.mul 6956 6941 6911) (by simp [layoutArguments])
  have h19 : t.indices 6913=t.indices 6912+t.indices 6956 := hEq (.add 6913 6912 6956) (by simp [layoutArguments])
  have hReadN : t.indices 64=N := (layout_frame s 64 (by decide)).trans hN
  have hReadLevel : t.indices 1051=level := (layout_frame s 1051 (by decide)).trans hLevel
  have hReadZero : t.indices 6990=0 := (layout_frame s 6990 (by decide)).trans hZero
  have hInputs : Inputs n w a u v nodes output t :=
    ⟨(layout_frame s 6900 (by decide)).trans h.order,(layout_frame s 6901 (by decide)).trans h.width,
      (layout_frame s 6902 (by decide)).trans h.matrix_eq,(layout_frame s 6903 (by decide)).trans h.left_eq,
      (layout_frame s 6904 (by decide)).trans h.right_eq,(layout_frame s 6905 (by decide)).trans h.nodes_eq,
      (layout_frame s 6906 (by decide)).trans h.output_eq⟩
  change Caches n N w level a u v nodes output t
  refine ⟨hInputs,?_,?_,?_,?_,hReadZero⟩
  all_goals try dsimp only [freshBase,rawEnd]
  all_goals simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,
    hReadN,hReadLevel,hReadZero,hInputs.order,hInputs.width,hInputs.matrix_eq,hInputs.left_eq,
    hInputs.right_eq,hInputs.nodes_eq,hInputs.output_eq,Nat.add_zero]
  all_goals ring

end NLAStructuredInverseArbitraryLayout
