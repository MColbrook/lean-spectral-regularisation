module

public import SpectralRegularisation.Implementation.RootBatchMeasuredGroupSceneWork

@[expose] public section

/-! Run all requested real components of a packed complex matrix-vector
product from one actual RAM scene. Every output block is still present
at its original address when the entire sequence halts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def componentChain : List (Bool×Bool) → Program
  | [] => [.halt]
  | pair::rest => sequenceProgram (routedProduct pair.1 pair.2) (componentChain rest)

def realGroupSum (a : MachineState) (w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (pair : Bool×Bool) (i : ℕ) :=
  ∑ j∈Finset.range w,mat pair.1 i j*rawComponent a pair.2 j

def rowTolerance (N b : ℕ) : ℝ := (N:ℝ)*(groupMesh b*(16*(N:ℝ)*groupScale b)+2*groupMesh b)

theorem component_chain (calls : List (Bool×Bool)) {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat) :
    ∃ (t : ℕ) (f : MachineState),execute (componentChain calls) t a=some f ∧ Halted (componentChain calls) f ∧
      t≤calls.length*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34) ∧
      f.indices 31=a.indices 31+calls.length*(w+rows) ∧ GroupFrame a f ∧
      ∀ k : Fin calls.length,∀ i<rows,
        |realGroupSum a w mat (calls.get k) i-f.memory (a.indices 31+k.val*(w+rows)+w+i)|≤rowTolerance N b := by
  induction calls generalizing a with
  | nil =>
    refine ⟨0,a,rfl,?_,by simp,by simp,⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,le_rfl⟩,?_⟩
    · simp [Halted,componentChain,pc]
    · intro k;exact Fin.elim0 k
  | cons pair rest ih =>
    obtain ⟨t,h,ex,ht,ct,fr,words,old⟩:=
      routed_measured pair.1 pair.2 a pc N b rows w scene.parameters (mat pair.1) (scene.entries pair.1)
        (scene.amplitudes pair.2) (scene.vs pair.2) (scene.cs pair.1) (scene.bs pair.1) (scene.resident pair.1)
    let c:={h with pc:=0}
    have grow : a.indices 31≤c.indices 31:=by change a.indices 31≤h.indices 31;omega
    obtain ⟨ix,rg⟩:=routed_frames pair.1 pair.2 ex
    have early : GroupFrame a c:=⟨ix,rg,old,grow⟩
    obtain ⟨u,g,run,done,cu,top,keep,remaining⟩:=ih c rfl (scene_at scene early)
    have cf : c.indices 31=a.indices 31+w+rows:=fr
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex ht run,halted_sequence _ _ _ done,?_,?_,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul];omega
    · change g.indices 31=_
      rw [List.length_cons,Nat.succ_mul,top,cf];omega
    · have hAll:=group_frame_trans early keep
      exact ⟨hAll.ix,hAll.reg,hAll.old,hAll.frontier⟩
    · intro k i hi
      change |realGroupSum a w mat ((pair::rest).get k) i-g.memory (a.indices 31+k.val*(w+rows)+w+i)|≤_
      refine Fin.cases ?_ (fun j=>?_) k
      · change |realGroupSum a w mat pair i-g.memory (a.indices 31+0*(w+rows)+w+i)|≤_
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [keep.old _ (by rw [cf];omega)]
        exact words i hi
      · have sw : realGroupSum c w mat (rest.get j) i=realGroupSum a w mat (rest.get j) i:=by
          unfold realGroupSum
          apply Finset.sum_congr rfl
          intro k hk;rw [raw_kept early _ k (scene.vs _ _ (Finset.mem_range.mp hk))]
        have atj:=remaining j i hi
        rw [sw,cf] at atj
        change |realGroupSum a w mat (rest.get j) i-g.memory (a.indices 31+(j.val+1)*(w+rows)+w+i)|≤_
        rw [show a.indices 31+(j.val+1)*(w+rows)+w+i=(a.indices 31+w+rows)+j.val*(w+rows)+w+i by ring]
        exact atj
end NLARootBatch.Packed
end
