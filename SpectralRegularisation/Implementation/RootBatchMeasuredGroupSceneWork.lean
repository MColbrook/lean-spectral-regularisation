module

public import SpectralRegularisation.Implementation.RootBatchRoutedDyadicProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
structure GroupFrame (a f : MachineState) : Prop where
  ix : ∀ q,132700≤q → f.indices q=a.indices q
  reg : ∀ q,132700≤q → f.registers q=a.registers q
  old : ∀ x,x<a.indices 31 → f.memory x=a.memory x
  frontier : a.indices 31≤f.indices 31

structure ComplexGroup (a : MachineState) (N b rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : Prop where
  parameters : GroupPrecision a N b rows w
  entries : ∀ mi i,i<rows → ∀ j,j<w → |mat mi i j|≤1
  amplitudes : ∀ vi j,j<w → |rawComponent a vi j|≤16*(N:ℝ)*groupScale b
  vs : ∀ vi j,j<w → a.indices (vectorPort vi)+j*a.indices 132704<a.indices 31
  cs : ∀ mi,a.indices (columnPort mi)+w≤a.indices 31
  bs : ∀ mi,a.indices (biasPort mi)+rows≤a.indices 31
  resident : ∀ mi,Resident (26*b) rows w (groupMantissa b:ℤ) (fun i j=>meshInt (mat mi i j) (groupMesh b))
    (a.indices (columnPort mi)) (a.indices (biasPort mi)) a.memory

theorem vec_hi (vi : Bool) : 132700≤vectorPort vi:=by cases vi <;> decide
theorem col_hi (mi : Bool) : 132700≤columnPort mi:=by cases mi <;> decide
theorem bias_hi (mi : Bool) : 132700≤biasPort mi:=by cases mi <;> decide

theorem raw_kept {a f : MachineState} (h : GroupFrame a f) (vi : Bool) (j : ℕ)
    (old : a.indices (vectorPort vi)+j*a.indices 132704<a.indices 31) :
    rawComponent f vi j=rawComponent a vi j := by
  unfold rawComponent
  rw [h.ix _ (vec_hi vi),h.ix _ (by decide)];exact h.old _ old

theorem scene_at {a f : MachineState} {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (scene : ComplexGroup a N b rows w mat) (h : GroupFrame a f) : ComplexGroup f N b rows w mat := by
  obtain ⟨g,ent,amp,vs,cs,bs,data⟩:=scene
  refine ⟨⟨(h.ix _ (by decide)).trans g.count,(h.ix _ (by decide)).trans g.height,
    (h.ix _ (by decide)).trans g.bits,(h.reg _ (by decide)).trans g.mesh,(h.reg _ (by decide)).trans g.limit,
    (h.reg _ (by decide)).trans g.radix,(h.reg _ (by decide)).trans g.place,g.positive,g.small,g.budget⟩,ent,?_,?_,?_,?_,?_⟩
  · intro vi j hj;rw [raw_kept h vi j (vs vi j hj)];exact amp vi j hj
  · intro vi j hj;rw [h.ix _ (vec_hi vi),h.ix _ (by decide)];exact (vs vi j hj).trans_le h.frontier
  · intro mi;rw [h.ix _ (col_hi mi)];exact (cs mi).trans h.frontier
  · intro mi;rw [h.ix _ (bias_hi mi)];exact (bs mi).trans h.frontier
  · intro mi;rw [h.ix _ (col_hi mi),h.ix _ (bias_hi mi)]
    exact (data mi).transport (a.indices 31) (cs mi) (bs mi) h.old

theorem group_frame_trans {a b f : MachineState} (ab : GroupFrame a b) (bf : GroupFrame b f) : GroupFrame a f :=
  ⟨fun q h=>(bf.ix q h).trans (ab.ix q h),fun q h=>(bf.reg q h).trans (ab.reg q h),
    fun x h=>(bf.old x (h.trans_le ab.frontier)).trans (ab.old x h),ab.frontier.trans bf.frontier⟩
end NLARootBatch.Packed
end
