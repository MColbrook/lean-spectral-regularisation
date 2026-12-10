module

public import SpectralRegularisation.Implementation.SourceGramProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLASourceGramLayout
  NLASourceGramAllocation NLASourceGramProgram

theorem cache_transfer (n w y u v anchor : ℕ) {s t : MachineState}
    (h : Caches n w y u v anchor s)
    (hi : ∀ i, 8000 ≤ i → t.indices i=s.indices i) : Caches n w y u v anchor t := by
  exact ⟨⟨(hi 8000 (by decide)).trans h.order,
    (hi 8001 (by decide)).trans h.width,
    (hi 8002 (by decide)).trans h.y_eq,
    (hi 8003 (by decide)).trans h.u_eq,
    (hi 8004 (by decide)).trans h.v_eq,
    (hi 8005 (by decide)).trans h.anchor_eq⟩,
    (hi 8010 (by decide)).trans h.zero,
    (hi 8011 (by decide)).trans h.two,
    (hi 8012 (by decide)).trans h.node_words,
    (hi 8013 (by decide)).trans h.square_words,
    (hi 8014 (by decide)).trans h.thin_words,
    (hi 8015 (by decide)).trans h.base_eq,
    (hi 8016 (by decide)).trans h.left_nodes,
    (hi 8017 (by decide)).trans h.right_nodes,
    (hi 8018 (by decide)).trans h.adjoint_y,
    (hi 8019 (by decide)).trans h.adjoint_u,
    (hi 8020 (by decide)).trans h.thin_product,
    (hi 8021 (by decide)).trans h.negative_v,
    (hi 8022 (by decide)).trans h.stacked_eq,
    (hi 8023 (by decide)).trans h.generator_left,
    (hi 8024 (by decide)).trans h.generator_right,
    (hi 8025 (by decide)).trans h.negative_adjoint_v,
    (hi 8026 (by decide)).trans h.gram_eq,
    (hi 8027 (by decide)).trans h.doubled_width⟩

def argumentLists : List (List Assignment) := [tableArguments,adjointArguments,thinArguments,negativeArguments,leftStackArguments,leftGeneratorArguments,rightGeneratorArguments,negativeAdjointArguments,productArguments]

theorem arguments_low : ∀ args∈argumentLists, ∀ a∈args, destination a<8000 := by decide

theorem arguments_frame (args : List Assignment) (ha : args∈argumentLists) (s : MachineState)
    (i : ℕ) (hi : 8000 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a hMem
  have hLow := arguments_low args ha a hMem
  omega

theorem arguments_cache (args : List Assignment) (ha : args∈argumentLists)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    Caches n w y u v anchor (run args s) :=
  cache_transfer n w y u v anchor h (arguments_frame args ha s)

theorem table_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLASourceAuxiliaryTablesProgram.Inputs n (leftNodes n w y u v anchor) (rightNodes n w y u v anchor) (run tableArguments s) := by
  constructor <;> simp [tableArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem adjoint_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLARectangularConjugateTranspose.Inputs n n y (adjointY n w y u v anchor) (run adjointArguments s) := by
  constructor <;> simp [adjointArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem thin_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLASourceGramThinProgram.Inputs n w y u (adjointU n w y u v anchor) (thinProduct n w y u v anchor) (run thinArguments s) := by
  constructor <;> simp [thinArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem negative_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : ((run negativeArguments s).indices 0=2*w*n ∧ (run negativeArguments s).indices 15=v ∧ (run negativeArguments s).indices 17=negativeV n w y u v anchor) := by
  refine ⟨?_,?_,?_⟩ <;> simp [negativeArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  ring

theorem left_stack_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLASourceRowStackProgram.Inputs w n (negativeV n w y u v anchor) (thinProduct n w y u v anchor) (stacked n w y u v anchor) (run leftStackArguments s) := by
  constructor <;> simp [leftStackArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem left_generator_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLARectangularConjugateTranspose.Inputs (w+w) n (stacked n w y u v anchor) (generatorLeft n w y u v anchor) (run leftGeneratorArguments s) := by
  constructor <;> simp [leftGeneratorArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem right_generator_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLASourceRowStackProgram.Inputs w n (thinProduct n w y u v anchor) v (generatorRight n w y u v anchor) (run rightGeneratorArguments s) := by
  constructor <;> simp [rightGeneratorArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem negative_adjoint_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLARectangularConjugateTranspose.Inputs w n (negativeV n w y u v anchor) (negativeAdjointV n w y u v anchor) (run negativeAdjointArguments s) := by
  constructor <;> simp [negativeAdjointArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
theorem product_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : NLAStoredStructuredProductProgram.Inputs (productData n w y u v anchor) (run productArguments s) := by
  constructor <;> simp [productArguments,productData,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq,h.zero,h.two,h.node_words,h.square_words,h.thin_words,h.base_eq,h.left_nodes,h.right_nodes,h.adjoint_y,h.adjoint_u,h.thin_product,h.negative_v,h.stacked_eq,h.generator_left,h.generator_right,h.negative_adjoint_v,h.gram_eq,h.doubled_width]
  
end NLASourceGramSetup

