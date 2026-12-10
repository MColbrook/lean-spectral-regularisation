module

public import SpectralRegularisation.Implementation.RootBatchFrozenGroupSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLARootBatch.Packed

/-- Actual 21-word Q record and the two resident real planes at its advertised addresses. -/
structure FinalQRecord (n b addr limit : ℕ) (mem : ℕ→ℝ) (q : ℕ→ℕ) (Q : Bool→ℕ→ℕ→ℝ) : Prop where
  words : ∀ x∈groupNaturalFields,mem (addr+x.1)=(q x.1:ℝ)
  width : q 0=n
  height : q 1=n
  bits : q 2=26*b
  mesh : mem (addr+15)=groupMesh b
  shift : mem (addr+16)=(groupMantissa b:ℝ)
  radix : mem (addr+17)=((2^(26*b):ℕ):ℝ)
  place : mem (addr+18)=((2^(26*b):ℕ):ℝ)^n
  positive : 1≤n
  budget : (2*n)^4≤2^b
  bounds : ∀ p i,i<n → ∀ j,j<n → |Q p i j|≤1
  columns : ∀ p:Bool,q (if p then 4 else 3)+n≤limit
  biases : ∀ p:Bool,q (if p then 6 else 5)+n≤limit
  data : ∀ p:Bool,Resident (26*b) n n (groupMantissa b:ℤ) (fun i j=>meshInt (Q p i j) (groupMesh b))
    (q (if p then 4 else 3)) (q (if p then 6 else 5)) mem

theorem stored_scene_natural (a : MachineState) (j : ℕ) (q : ℕ→ℕ) (x : ℕ×ℕ) (hx:x∈groupNaturalFields) :
    (storedScene (groupAt a j) q).indices x.2=q x.1 := by
  classical
  have ex:∃ o,(o,x.2)∈groupNaturalFields:=⟨x.1,by simpa using hx⟩
  have uq:∀ y∈groupNaturalFields,∀ z∈groupNaturalFields,y.2=z.2 → y.1=z.1:=by decide +kernel
  have ch : Classical.choose ex=x.1:=uq _ (Classical.choose_spec ex) x hx rfl
  have lo : ∀ y∈groupNaturalFields,y.2≠132752 ∧ y.2≠132758:=by decide +kernel
  simp [storedScene,directoryView,(lo _ hx).1,(lo _ hx).2,ex,ch]

theorem stored_scene_real (a : MachineState) (j : ℕ) (q : ℕ→ℕ) (x : ℕ×ℕ) (hx:x∈groupRealFields) :
    (storedScene (groupAt a j) q).registers x.2=a.memory (a.indices 133001+21*j+x.1) := by
  classical
  let c:=selectedGroupState (groupAt a j)
  obtain ⟨ptr,_,mem,_,_,_⟩:=selected_group_addresses (groupAt a j)
  have ex:∃ o,(o,x.2)∈groupRealFields:=⟨x.1,by simpa using hx⟩
  have uq:∀ y∈groupRealFields,∀ z∈groupRealFields,y.2=z.2 → y.1=z.1:=by decide +kernel
  have ch : Classical.choose ex=x.1:=uq _ (Classical.choose_spec ex) x hx rfl
  change (directoryView c q).registers x.2=_
  simp only [directoryView,ex,dif_pos,ch,c,mem,ptr]
  simp [groupAt]

theorem pending_of_record (a : MachineState) (j n b limit : ℕ) (q : ℕ→ℕ) (Q : Bool→ℕ→ℕ→ℝ)
    (rec : FinalQRecord n b (a.indices 133001+21*j) limit a.memory q Q) (fits:limit≤a.indices 133011) :
    let s:=storedScene (groupAt a j) q
    PendingThin s n b n n Q ∧ (∀ p,s.indices (columnPort p)+n≤limit) ∧ (∀ p,s.indices (biasPort p)+n≤limit) := by
  intro s
  let c:=selectedGroupState (groupAt a j)
  obtain ⟨_,top,mem,_,_,_⟩:=selected_group_addresses (groupAt a j)
  have ctop:s.indices 31=a.indices 133011:= by
    change (directoryView c q).indices 31=_
    rw [directory_index_prior _ _ _ (by simp [groupNaturalFields]) (by decide) (by decide)]
    simpa [c,groupAt] using top
  have smem:s.memory=a.memory:=mem
  have col(p:Bool):s.indices (columnPort p)=q (if p then 4 else 3):=by
    cases p
    · exact stored_scene_natural a j q (3,132707) (by decide)
    · exact stored_scene_natural a j q (4,132708) (by decide)
  have bias(p:Bool):s.indices (biasPort p)=q (if p then 6 else 5):=by
    cases p
    · exact stored_scene_natural a j q (5,132709) (by decide)
    · exact stored_scene_natural a j q (6,132710) (by decide)
  have co (p:Bool):s.indices (columnPort p)+n≤limit:=by rw [col];exact rec.columns p
  have bi (p:Bool):s.indices (biasPort p)+n≤limit:=by rw [bias];exact rec.biases p
  refine ⟨⟨⟨(stored_scene_natural a j q (0,132700) (by decide)).trans rec.width,
    (stored_scene_natural a j q (1,132701) (by decide)).trans rec.height,
    (stored_scene_natural a j q (2,132702) (by decide)).trans rec.bits,
    (stored_scene_real a j q (15,132730) (by decide)).trans rec.mesh,
    (stored_scene_real a j q (16,132731) (by decide)).trans rec.shift,
    (stored_scene_real a j q (17,132732) (by decide)).trans rec.radix,
    (stored_scene_real a j q (18,132733) (by decide)).trans rec.place,rec.positive,le_rfl,rec.budget⟩,
    rec.bounds,fun p=>by rw [ctop];exact (co p).trans fits,fun p=>by rw [ctop];exact (bi p).trans fits,?_⟩,co,bi⟩
  intro p;rw [col,bias,smem];exact rec.data p
end NLARootBatch.FinalQ
end
