module

public import SpectralRegularisation.Implementation.RootBatchDyadicGroupPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def routedProduct (mi vi : Bool) := sequenceProgram (productSetup mi vi) measuredProduct

theorem routed_frames (mi vi : Bool) {a f : MachineState} {t : ℕ}
    (ex : execute (routedProduct mi vi) t a=some f) :
    (∀ i : ℕ, 132700 ≤ i → f.indices i=a.indices i) ∧ (∀ i : ℕ, 132700 ≤ i → f.registers i=a.registers i) := by
  constructor
  · apply execute_keeps_large_indices _ _ _ _ _ _ ex
    cases mi <;> cases vi <;> unfold programIndexWritesBelow <;> decide +kernel
  · apply execute_keeps_large_reals _ _ _ _ _ _ ex
    cases mi <;> cases vi <;> unfold programRealWritesBelow <;> decide +kernel

theorem measured_frontier {a f : MachineState} {t : ℕ} (run : execute measuredProduct t a=some f) :
    f.indices 31=a.indices 31 := by
  exact execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run

structure GroupPrecision (a : MachineState) (N b rows w : ℕ) : Prop where
  count : a.indices 132700=w
  height : a.indices 132701=rows
  bits : a.indices 132702=26*b
  mesh : a.registers 132730=groupMesh b
  limit : a.registers 132731=(groupMantissa b:ℝ)
  radix : a.registers 132732=((2^(26*b):ℕ):ℝ)
  place : a.registers 132733=((2^(26*b):ℕ):ℝ)^rows
  positive : 1≤N
  small : w≤N
  budget : (2*N)^4≤2^b

def rawComponent (a : MachineState) (vi : Bool) (j : ℕ) :=
  a.memory (a.indices (vectorPort vi)+j*a.indices 132704)

theorem routed_measured (mi vi : Bool) (a : MachineState) (pc : a.pc=0) (N b rows w : ℕ)
    (g : GroupPrecision a N b rows w) (mat : ℕ→ℕ→ℝ) (entries : ∀ i<rows,∀ j<w,|mat i j|≤1)
    (observed : ∀ j<w,|rawComponent a vi j|≤16*(N:ℝ)*groupScale b)
    (vec : ∀ j<w,a.indices (vectorPort vi)+j*a.indices 132704<a.indices 31)
    (col : a.indices (columnPort mi)+w≤a.indices 31) (bias : a.indices (biasPort mi)+rows≤a.indices 31)
    (tab : Resident (26*b) rows w (groupMantissa b:ℤ) (fun i j=>meshInt (mat i j) (groupMesh b))
      (a.indices (columnPort mi)) (a.indices (biasPort mi)) a.memory) :
    ∃ (t : ℕ) (f : MachineState),execute (routedProduct mi vi) t a=some f ∧ Halted (routedProduct mi vi) f ∧
      t≤w*(7*(26*b)+37)+rows*(7*(26*b)+27)+33 ∧ f.indices 31=a.indices 31+w+rows ∧
      (∀ i<rows,|(∑ j∈Finset.range w,mat i j*rawComponent a vi j)-f.memory (a.indices 31+w+i)|≤
        (N:ℝ)*(groupMesh b*(16*(N:ℝ)*groupScale b)+2*groupMesh b)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨head,hhead⟩:=product_setup mi vi a pc
  let c:={assigned mi vi a with pc:=0}
  have cfg : QueryConfig mi vi a c:={assigned_config mi vi a with}
  have data (j : ℕ) : QuantArray.atWord c j=rawComponent a vi j:=by
    unfold QuantArray.atWord rawComponent
    rw [cfg.memory,cfg.vector,cfg.stride]
  obtain ⟨u,f,ex,h,clock,values,frame⟩:=measured_dyadic c rfl N b rows w g.positive g.small g.budget mat
    entries (fun j hj=>by rw [data];exact observed j hj) cfg.zero (cfg.precision.trans g.bits)
    (cfg.mesh.trans g.mesh) (cfg.mantissa.trans g.limit) (by simpa using cfg.radix.trans g.radix)
    (cfg.count.trans g.count) (fun j hj=>by rw [cfg.vector,cfg.stride,cfg.first];exact vec j hj)
    (by rwa [cfg.col,cfg.first]) (by rwa [cfg.bias,cfg.first]) (cfg.input.trans cfg.first.symm)
    cfg.unit (cfg.dim.trans g.count) (cfg.bound.trans g.limit) (cfg.height.trans g.height) cfg.secondZero
    (cfg.packedRadix.trans g.radix) (cfg.place.trans g.place) (by rw [cfg.outputScale,g.mesh])
    (by rw [cfg.first,cfg.output,g.count]) (by rwa [cfg.col,cfg.bias,cfg.memory])
  have fg:=measured_frontier ex
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ head hhead ex,halted_sequence _ _ _ h,by omega,?_,?_,?_⟩
  · exact fg.trans (by rw [cfg.frontier,g.count,g.height])
  · intro i hi
    simpa only [relocateState,data,cfg.output,g.count] using values i hi
  · intro x hx
    exact (frame x (cfg.first.symm ▸ hx)).trans (congrFun cfg.memory x)
end NLARootBatch.Packed
end
