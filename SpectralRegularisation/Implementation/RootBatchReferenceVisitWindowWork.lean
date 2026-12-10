module

public import SpectralRegularisation.Implementation.RootBatchReferenceAppendWindowOffsetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellWordListWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem WindowReady.at_pc {n h start:ℕ} {x:Fin n→ℂ} {I:GridKey} {a:MachineState} (r:WindowReady x h start I a) (next:ℕ):
    WindowReady x h start I {a with pc:=next}:=
  ⟨r.dimension,r.level,r.stride,r.startAddr,r.depth,r.leaves,r.radix,r.cx,r.cy,r.room,r.stored⟩
theorem WindowReady.relocated {n h start:ℕ} {x:Fin n→ℂ} {I:GridKey} {a:MachineState} (r:WindowReady x h start I a) (offset:ℕ):
    WindowReady x h start I (relocateState offset a):=
  ⟨r.dimension,r.level,r.stride,r.startAddr,r.depth,r.leaves,r.radix,r.cx,r.cy,r.room,r.stored⟩

def visitWindow (K:ℕ):List (Offset K)→Program
  | []=>[.halt]
  | o::os=>sequenceProgram (appendWindowOffset K o) (visitWindow K os)

theorem visit_window {n:ℕ} (x:Fin n→ℂ) (h start K:ℕ) (I:GridKey) (rad:∀ i,‖x i‖≤2)
    (os:List (Offset K)) (nd:os.Nodup) (a:MachineState) (pc:a.pc=0) (ready:WindowReady x h start I a):
    ∃ (t:ℕ) (f:MachineState) (xs:List (Fin n)),execute (visitWindow K os) t a=some f ∧ Halted (visitWindow K os) f ∧
      t≤(16*Nat.clog 2 (n+1)+66)*os.length+11*xs.length ∧ f.indices 31=a.indices 31+xs.length ∧
      xs.Nodup ∧ (∀ i:Fin n,i∈xs ↔ ∃ o∈os,sourceKey (cellWidth h) (x i)=offsetCell K I o) ∧
      StoredOrdinals xs (a.indices 31) f.memory ∧ WindowReady x h start I f ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+xs.length≤z → f.memory z=a.memory z) ∧
      (∀ k,windowIndexKept k → f.indices k=a.indices k) ∧ ∀ k,windowRealKept k → f.registers k=a.registers k:=by
  classical
  induction os generalizing a with
  | nil=>
    refine ⟨0,a,[],rfl,?_,by simp,by simp,List.nodup_nil,by simp,?_,ready,?_,?_,?_⟩
    · simp [visitWindow,Halted,pc]
    · intro i hi;simp at hi
    · intros;rfl
    · intros;rfl
    · intros;rfl
  | cons o os ih=>
    obtain ⟨no,rest⟩:=List.nodup_cons.mp nd
    obtain ⟨u,b,l,r,one,hb,uc,bf,slice,rb,bm,bi,br⟩:=append_window_offset x h start K I o a pc rad ready
    obtain ⟨ys,ny,yd,ym,yw⟩:=slice.word_list
    let e:={b with pc:=0}
    have er:WindowReady x h start I e:=rb.at_pc 0
    obtain ⟨v,f,zs,more,hf,vc,ff,zd,zm,zw,rf,fm,fi,fr⟩:=ih rest e rfl er
    have eb:e.indices 31=a.indices 31+ys.length:=by change b.indices 31=_;rw [bf,ny]
    rw [eb] at ff zw fm
    have keepWords:StoredOrdinals ys (a.indices 31) f.memory:=by
      apply yw.transport
      intro k lo hi;exact fm k (Or.inl hi)
    have dis:ys.Disjoint zs:=by
      intro i iy iz
      obtain ⟨w,ow,eq⟩:=(zm i).mp iz
      have same:offsetCell K I o=offsetCell K I w:=((ym i).mp iy).symm.trans eq
      have eqo:o=w:=(offset_injective K I) same
      exact no (eqo ▸ ow)
    refine ⟨_,_,ys++zs,execute_sequence _ _ _ _ _ _ _ one hb more,halted_sequence _ _ _ hf,?_,?_,?_,?_,
      keepWords.join zw,rf.relocated _,?_,?_,?_⟩
    · change u+1+v≤_;simp only [List.length_cons,List.length_append,Nat.mul_add,Nat.mul_one]
      rw [←ny] at uc;omega
    · change f.indices 31=_;rw [ff,List.length_append,Nat.add_assoc]
    · exact List.nodup_append.mpr ⟨yd,zd,by intro i hi j hj eq;subst j;exact dis hi hj⟩
    · intro i;rw [List.mem_append,ym,zm]
      constructor
      · rintro (head|⟨w,hw,m⟩)
        · exact ⟨o,List.mem_cons_self,head⟩
        · exact ⟨w,List.mem_cons_of_mem _ hw,m⟩
      · rintro ⟨w,hw,m⟩
        rcases List.mem_cons.mp hw with eq|ow
        · subst w;exact Or.inl m
        · exact Or.inr ⟨w,ow,m⟩
    · intro k guard
      simp only [List.length_append] at guard
      have newfree:k<a.indices 31+ys.length ∨ a.indices 31+ys.length+zs.length≤k:=by omega
      have oldfree:k<a.indices 31 ∨ a.indices 31+(r-l)≤k:=by omega
      exact (fm k newfree).trans (bm k oldfree)
    · intro k ok;exact (fi k ok).trans (bi k ok)
    · intro k ok;exact (fr k ok).trans (br k ok)
end NLARootBatch.MomentGeometry
end
