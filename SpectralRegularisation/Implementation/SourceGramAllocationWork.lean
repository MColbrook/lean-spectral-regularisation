module

public import SpectralRegularisation.Implementation.SourceGramLayoutWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramAllocation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLASourceGramLayout

structure Caches (n w y u v anchor : ℕ) (s : MachineState) : Prop extends Inputs n w y u v anchor s where
  zero : s.indices 8010=0
  two : s.indices 8011=2
  node_words : s.indices 8012=2*n
  square_words : s.indices 8013=2*n*n
  thin_words : s.indices 8014=2*n*w
  base_eq : s.indices 8015=base n w y u v anchor
  left_nodes : s.indices 8016=leftNodes n w y u v anchor
  right_nodes : s.indices 8017=rightNodes n w y u v anchor
  adjoint_y : s.indices 8018=adjointY n w y u v anchor
  adjoint_u : s.indices 8019=adjointU n w y u v anchor
  thin_product : s.indices 8020=thinProduct n w y u v anchor
  negative_v : s.indices 8021=negativeV n w y u v anchor
  stacked_eq : s.indices 8022=stacked n w y u v anchor
  generator_left : s.indices 8023=generatorLeft n w y u v anchor
  generator_right : s.indices 8024=generatorRight n w y u v anchor
  negative_adjoint_v : s.indices 8025=negativeAdjointV n w y u v anchor
  gram_eq : s.indices 8026=gram n w y u v anchor
  doubled_width : s.indices 8027=w+w

/-- All addresses are derived by the31 actual ordinary Nat assignments.
The proof uses their syntactic SSA certificate rather than unfolding an
exponentially nested update expression. -/
theorem allocation_values (n w y u v anchor : ℕ) (s : MachineState) (h : Inputs n w y u v anchor s) :
    Caches n w y u v anchor (run allocationArguments s) := by
  let t := run allocationArguments s
  have he (a : Assignment) (ha : a∈allocationArguments) :
      t.indices (destination a)=value a t.indices :=
    NLANaturalIndexSSA.run_equations allocationArguments allocation_safe s a ha
  have hInput : Inputs n w y u v anchor t :=
    ⟨(allocation_preserves_input s 8000 (by decide) (by decide)).trans h.order,
      (allocation_preserves_input s 8001 (by decide) (by decide)).trans h.width,
      (allocation_preserves_input s 8002 (by decide) (by decide)).trans h.y_eq,
      (allocation_preserves_input s 8003 (by decide) (by decide)).trans h.u_eq,
      (allocation_preserves_input s 8004 (by decide) (by decide)).trans h.v_eq,
      (allocation_preserves_input s 8005 (by decide) (by decide)).trans h.anchor_eq⟩
  have hZero : t.indices 8010=0 := he (.literal 8010 0) (by simp [allocationArguments])
  have hTwo : t.indices 8011=2 := he (.literal 8011 2) (by simp [allocationArguments])
  have hOne : t.indices 8039=1 := he (.literal 8039 1) (by simp [allocationArguments])
  have hSquare : t.indices 8030=t.indices 8000*t.indices 8000 := he (.mul 8030 8000 8000) (by simp [allocationArguments])
  have hSquareWords : t.indices 8013=t.indices 8030*t.indices 8011 := he (.mul 8013 8030 8011) (by simp [allocationArguments])
  have hThin : t.indices 8031=t.indices 8000*t.indices 8001 := he (.mul 8031 8000 8001) (by simp [allocationArguments])
  have hThinWords : t.indices 8014=t.indices 8031*t.indices 8011 := he (.mul 8014 8031 8011) (by simp [allocationArguments])
  have hNodeWords : t.indices 8012=t.indices 8000*t.indices 8011 := he (.mul 8012 8000 8011) (by simp [allocationArguments])
  have hs : t.indices 8013=2*n*n := by rw [hSquareWords,hSquare,hInput.order,hTwo];ring
  have ht : t.indices 8014=2*n*w := by rw [hThinWords,hThin,hInput.order,hInput.width,hTwo];ring
  have hn : t.indices 8012=2*n := by rw [hNodeWords,hInput.order,hTwo];ring
  have h32 : t.indices 8032=t.indices 8002+t.indices 8003 := he (.add 8032 8002 8003) (by simp [allocationArguments])
  have h33 : t.indices 8033=t.indices 8032+t.indices 8004 := he (.add 8033 8032 8004) (by simp [allocationArguments])
  have h34 : t.indices 8034=t.indices 8033+t.indices 8005 := he (.add 8034 8033 8005) (by simp [allocationArguments])
  have h35 : t.indices 8035=t.indices 8034+t.indices 8013 := he (.add 8035 8034 8013) (by simp [allocationArguments])
  have h36 : t.indices 8036=t.indices 8035+t.indices 8013 := he (.add 8036 8035 8013) (by simp [allocationArguments])
  have h37 : t.indices 8037=t.indices 8036+t.indices 8014 := he (.add 8037 8036 8014) (by simp [allocationArguments])
  have h38 : t.indices 8038=t.indices 8037+t.indices 8014 := he (.add 8038 8037 8014) (by simp [allocationArguments])
  have hBaseRaw : t.indices 8015=t.indices 8038+t.indices 8039 := he (.add 8015 8038 8039) (by simp [allocationArguments])
  have hBase : t.indices 8015=base n w y u v anchor := by
    simp only [hBaseRaw,h38,h37,h36,h35,h34,h33,h32,hInput.y_eq,hInput.u_eq,hInput.v_eq,hInput.anchor_eq,hs,ht,hOne]
    dsimp [base]
    ring
  have h16 : t.indices 8016=t.indices 8015+t.indices 8010 := he (.add 8016 8015 8010) (by simp [allocationArguments])
  have h17 : t.indices 8017=t.indices 8016+t.indices 8012 := he (.add 8017 8016 8012) (by simp [allocationArguments])
  have h18 : t.indices 8018=t.indices 8017+t.indices 8012 := he (.add 8018 8017 8012) (by simp [allocationArguments])
  have h19 : t.indices 8019=t.indices 8018+t.indices 8013 := he (.add 8019 8018 8013) (by simp [allocationArguments])
  have h20 : t.indices 8020=t.indices 8019+t.indices 8014 := he (.add 8020 8019 8014) (by simp [allocationArguments])
  have h21 : t.indices 8021=t.indices 8020+t.indices 8014 := he (.add 8021 8020 8014) (by simp [allocationArguments])
  have h22 : t.indices 8022=t.indices 8021+t.indices 8014 := he (.add 8022 8021 8014) (by simp [allocationArguments])
  have h40 : t.indices 8040=t.indices 8022+t.indices 8014 := he (.add 8040 8022 8014) (by simp [allocationArguments])
  have h23 : t.indices 8023=t.indices 8040+t.indices 8014 := he (.add 8023 8040 8014) (by simp [allocationArguments])
  have h41 : t.indices 8041=t.indices 8023+t.indices 8014 := he (.add 8041 8023 8014) (by simp [allocationArguments])
  have h24 : t.indices 8024=t.indices 8041+t.indices 8014 := he (.add 8024 8041 8014) (by simp [allocationArguments])
  have h42 : t.indices 8042=t.indices 8024+t.indices 8014 := he (.add 8042 8024 8014) (by simp [allocationArguments])
  have h25 : t.indices 8025=t.indices 8042+t.indices 8014 := he (.add 8025 8042 8014) (by simp [allocationArguments])
  have h26 : t.indices 8026=t.indices 8025+t.indices 8014 := he (.add 8026 8025 8014) (by simp [allocationArguments])
  have h27 : t.indices 8027=t.indices 8001+t.indices 8001 := he (.add 8027 8001 8001) (by simp [allocationArguments])
  have hl : t.indices 8016=leftNodes n w y u v anchor := by simpa only [leftNodes,hBase,hZero,Nat.add_zero] using h16
  have hr : t.indices 8017=rightNodes n w y u v anchor := by simpa only [rightNodes,hl,hn] using h17
  have hay : t.indices 8018=adjointY n w y u v anchor := by simpa only [adjointY,hr,hn] using h18
  have hau : t.indices 8019=adjointU n w y u v anchor := by simpa only [adjointU,hay,hs] using h19
  have hp : t.indices 8020=thinProduct n w y u v anchor := by simpa only [thinProduct,hau,ht] using h20
  have hnv : t.indices 8021=negativeV n w y u v anchor := by simpa only [negativeV,hp,ht] using h21
  have hst : t.indices 8022=stacked n w y u v anchor := by simpa only [stacked,hnv,ht] using h22
  have hul : t.indices 8023=generatorLeft n w y u v anchor := by
    simp only [h23,h40,hst,ht]
    dsimp [generatorLeft]
    ring
  have hur : t.indices 8024=generatorRight n w y u v anchor := by
    simp only [h24,h41,hul,ht]
    dsimp [generatorRight]
    ring
  have hnav : t.indices 8025=negativeAdjointV n w y u v anchor := by
    simp only [h25,h42,hur,ht]
    dsimp [negativeAdjointV]
    ring
  have hg : t.indices 8026=gram n w y u v anchor := by simpa only [gram,hnav,ht] using h26
  refine ⟨hInput,hZero,hTwo,hn,hs,ht,hBase,hl,hr,hay,hau,hp,hnv,hst,hul,hur,hnav,hg,?_⟩
  simpa only [hInput.width] using h27

theorem allocation_execute (n w y u v anchor : ℕ) (s : MachineState) (hp : s.pc=0)
    (h : Inputs n w y u v anchor s) :
    execute (program allocationArguments) 31 s=some (run allocationArguments s) ∧
      Halted (program allocationArguments) (run allocationArguments s) ∧
      Caches n w y u v anchor (run allocationArguments s) ∧
      (run allocationArguments s).memory=s.memory ∧ (run allocationArguments s).registers=s.registers ∧
      (∀ i, 8050 ≤ i → (run allocationArguments s).indices i=s.indices i) := by
  obtain ⟨he,hh,_⟩ := program_correct allocationArguments s hp
  exact ⟨he,hh,allocation_values n w y u v anchor s h,run_memory _ _,run_reals _ _,allocation_high_frame s⟩

end NLASourceGramAllocation
