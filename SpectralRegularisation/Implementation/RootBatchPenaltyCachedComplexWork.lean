module

public import SpectralRegularisation.Implementation.RootBatchPenaltyComponentQueryWork

@[expose] public section

/-! Query both cached parts of the explicit matrix with the same
physical right sign words. Only the two adjacent output vectors
may change. The tables stay resident for the next update. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.Gather NLAResolventTrueVectors
  NLARootLocalStagePotential NLABalancedRecoveryStageSequence

def twoComponents := sequenceProgram (componentQuery false) (componentQuery true)
abbrev clean (i : ℕ) := (64 ≤ i ∧ i<131000) ∨ 131040 ≤ i

structure PairCache (n bits : ℕ) (H : ℤ) (M : Bool→ℕ→ℕ→ℤ) (a : MachineState) : Prop where
  dim : a.indices 130800=n
  kb : a.indices 131161=bits
  bias : a.registers 131160=(H:ℝ)
  radix : a.registers 131161=((2^bits:ℕ):ℝ)
  width : a.registers 131162=((2^bits:ℕ):ℝ)^n
  tables : ∀ side,Resident bits n n H (M side) (a.indices (colSlot side)) (a.indices (biasSlot side)) a.memory
  cols : ∀ side,a.indices (colSlot side)+n≤a.indices 131150
  biases : ∀ side,a.indices (biasSlot side)+n≤a.indices 131150
  rawLive : a.indices 131166+n≤a.indices 131150
  nomLive : a.indices 131167<a.indices 131150

theorem PairCache.frame {n bits : ℕ} {H : ℤ} {M : Bool→ℕ→ℕ→ℤ} {a s : MachineState}
    (c : PairCache n bits H M a) (ix : ∀ i,clean i → s.indices i=a.indices i ∧ s.registers i=a.registers i)
    (mem : ∀ j,j<a.indices 131150 → s.memory j=a.memory j) : PairCache n bits H M s := by
  have col (side : Bool) : clean (colSlot side):=by cases side <;> unfold clean colSlot <;> decide
  have bias (side : Bool) : clean (biasSlot side):=by cases side <;> unfold clean biasSlot <;> decide
  refine ⟨((ix _ (by decide)).1).trans c.dim,((ix _ (by decide)).1).trans c.kb,((ix _ (by decide)).2).trans c.bias,
    ((ix _ (by decide)).2).trans c.radix,((ix _ (by decide)).2).trans c.width,?_,?_,?_,?_,?_⟩
  · intro side;rw [(ix _ (col side)).1,(ix _ (bias side)).1]
    exact (c.tables side).transport _ (c.cols _) (c.biases _) mem
  · intro side;rw [(ix _ (col side)).1,(ix 131150 (by decide)).1];exact c.cols _
  · intro side;rw [(ix _ (bias side)).1,(ix 131150 (by decide)).1];exact c.biases _
  · rw [(ix 131166 (by decide)).1,(ix 131150 (by decide)).1];exact c.rawLive
  · rw [(ix 131167 (by decide)).1,(ix 131150 (by decide)).1];exact c.nomLive

theorem cached_complex {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (start signs : MachineState) (ticks : ℕ) (sg : Signed p D z start signs ticks)
    (a : MachineState) (pc : a.pc=0) (bits : ℕ) (H : ℤ) (M : Bool→ℕ→ℕ→ℤ)
    (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ side,∀ i<n,∀ j<n,-H≤M side i j ∧ M side i j≤H) (c : PairCache n bits H M a)
    (raw : ∀ j<n,a.memory (a.indices 131166+j)=signs.memory (rawSignBase true n start+j))
    (nom : a.memory (a.indices 131167)=signs.memory (nominalSignBase true n start)) :
    ∃ t f,execute twoComponents t a=some f ∧ Halted twoComponents f ∧ t≤2*(11*n+n*(7*bits+27)+29)+1 ∧
      (∀ side,∀ i<n,f.memory (outputPtr side a+i)=∑ j∈Finset.range n,(a.registers 131163*(M side i j:ℝ))*
        signs.memory (nominalSignBase true n start+j)) ∧ PairCache n bits H M f ∧
      (∀ x,(x<a.indices 131150 ∨ a.indices 131150+2*n≤x) → f.memory x=a.memory x) ∧
      (∀ i,clean i → f.indices i=a.indices i ∧ f.registers i=a.registers i) := by
  have r : outputPtr false a=a.indices 131150:=by simp [outputPtr]
  obtain ⟨t,g,ex,h,ct,row,frame,ix⟩:=component_exec p D z start signs ticks sg a pc false bits H (M false)
    H1 radixSize (bounds _) c.dim c.kb c.bias c.radix c.width (c.tables _) (by rw [r];exact c.cols _)
      (by rw [r];exact c.biases _) raw nom
  let s:={g with pc:=0}
  have jx (i : ℕ) (cl : clean i) : s.indices i=a.indices i ∧ s.registers i=a.registers i:=ix i cl
  have lowWords (x : ℕ) (hb : x<a.indices 131150) : s.memory x=a.memory x:=frame x (Or.inl (by rw [r];exact hb))
  have k:=c.frame jx lowWords
  have si : outputPtr true s=a.indices 131150+n:=by simp [outputPtr,(jx 131150 (by decide)).1,k.dim]
  have qr : s.indices 131150=a.indices 131150:=(jx _ (by decide)).1
  have post : s.indices 131150≤outputPtr true s:=by rw [si,qr];omega
  obtain ⟨v,last,ey,hy,cv,im,fr,keep⟩:=component_exec p D z start signs ticks sg s rfl true bits H (M true)
    H1 radixSize (bounds _) k.dim k.kb k.bias k.radix k.width (k.tables _) ((k.cols _).trans post)
    ((k.biases _).trans post) (fun j hj=>by rw [(jx 131166 (by decide)).1];exact (lowWords _ (by have:=c.rawLive;omega)).trans (raw j hj))
    (by rw [(jx 131167 (by decide)).1];exact (lowWords _ c.nomLive).trans nom)
  have joined (i : ℕ) (cl : clean i) : last.indices i=a.indices i ∧ last.registers i=a.registers i:=
    ⟨((keep i cl).1).trans (jx i cl).1,((keep i cl).2).trans (jx i cl).2⟩
  have before (x : ℕ) (hx : x<a.indices 131150) : last.memory x=a.memory x:=
    (fr x (Or.inl (by rw [si];omega))).trans (lowWords x hx)
  let f:=relocateState (componentQuery false).length last
  have cache : PairCache n bits H M f:=c.frame (fun i hi=>joined i hi) before
  have all:=execute_sequence (componentQuery false) (componentQuery true) a g last t v ex h ey
  refine ⟨_,f,all,halted_sequence _ _ _ hy,by omega,?_,cache,?_,joined⟩
  · intro side i hi
    cases side
    · exact (fr _ (Or.inl (by rw [r,si];omega))).trans (row i hi)
    · have eq : outputPtr true a=outputPtr true s:=by simp [outputPtr,c.dim,k.dim,qr]
      rw [eq];exact (im i hi).trans (by rw [(jx 131163 (by decide)).2])
  · intro x hx
    rcases hx with low|high
    · exact before x low
    · exact (fr x (Or.inr (by rw [si];omega))).trans (frame x (Or.inr (by rw [r];omega)))

end NLARootBatch.Proxy
end
