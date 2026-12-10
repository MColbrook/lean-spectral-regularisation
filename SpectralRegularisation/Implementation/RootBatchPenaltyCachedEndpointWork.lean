module

public import SpectralRegularisation.Implementation.RootBatchPenaltyCachedComplexWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyProxyEndpointWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyRadixWork

@[expose] public section

/-! The two physical real-component queries and the full coefficient
caller execute consecutively. Its only numerical approximation comes
from the cached explicit matrix. Every retained nominal contribution
is computed exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Proxy
open Matrix DeterministicSpectralRegularisation NLARootBatch.Gather NLARootBatch.Log NLARootBatch.Packed
  NLAResolventTrueVectors NLARootLocalStagePotential NLABalancedRecoveryStageSequence

def cachedProxy := sequenceProgram twoComponents proxyCode
def meshMatrix (p : Parameters) (M : Bool→ℕ→ℕ→ℤ) : CMatrix p.n :=
  fun i j=>⟨penaltyMesh p*(M false i.val j.val:ℝ),penaltyMesh p*(M true i.val j.val:ℝ)⟩

theorem nominal_word_small {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (ζ : Fin n→ℂ)
    (start sig : MachineState) (ticks : ℕ) (sg : Signed p D ζ start sig ticks) (side : Bool) (j : Fin n) :
    |sig.memory (nominalSignBase side n start+j.val)|≤1 := by
  obtain ⟨k,_,words⟩:=signed_query_inputs p D ζ start sig ticks sg
  obtain ⟨σ,num⟩:=words side
  obtain ⟨lo,hi,_,ss⟩:=num j.val j.isLt
  have den : (1:ℝ)≤(scalingDenominator true n k:ℝ):=by
    exact_mod_cast (show 1≤scalingDenominator true n k by have:=scalingDenominator_positive true n k (by have:=D.dimension;omega);omega)
  have cap : |(σ j.val:ℝ)|≤1:=abs_le.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  rw [ss,abs_div,abs_of_pos (by linarith : 0<(scalingDenominator true n k:ℝ))]
  exact (div_le_iff₀ (by linarith)).2 (by simpa only [one_mul] using cap.trans den)

theorem cached_proxy_coefficient (p : Parameters) (D : SourceData p.n 1 1) (ζ : Fin p.n→ℂ)
    (start sig : MachineState) (ticks : ℕ) (sg : Signed p D ζ start sig ticks)
    (E : CMatrix p.n) (a : MachineState) (pc : a.pc=0) (M : Bool→ℕ→ℕ→ℤ)
    (c : PairCache p.n (fieldBits p) (penaltyHeight p:ℤ) M a)
    (bounds : ∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ))
    (mesh : a.registers 131163=penaltyMesh p)
    (accurate : ∀ side,∀ i j : Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p)
    (raw : ∀ j<p.n,a.memory (a.indices 131166+j)=sig.memory (rawSignBase true p.n start+j))
    (nom : a.memory (a.indices 131167)=sig.memory (nominalSignBase true p.n start))
    (u : ∀ j : Fin p.n,a.memory (a.indices 130805+j.val)=sig.memory (nominalSignBase false p.n start+j.val))
    (v : ∀ j : Fin p.n,a.memory (a.indices 130806+j.val)=sig.memory (nominalSignBase true p.n start+j.val))
    (uLive : a.indices 130805+p.n≤a.indices 131150) (vLive : a.indices 130806+p.n≤a.indices 131150)
    (hist : recordBase p.n (a.indices 130801) (a.indices 130802)≤a.indices 131150)
    (level : a.indices 91010=p.L) (delta : a.registers 90000=p.delta) (radius : a.registers 106180=p.radius) :
    ∃ t f,execute cachedProxy t a=some f ∧ Halted cachedProxy f ∧
      t≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+a.indices 130802*(16*p.n+37)+16*p.n+60 ∧
      ‖published f-coefficient p (proxyMatrix E (a.indices 130801) (a.indices 130802) a.memory)
        (nominalDirection p.n a)‖≤1/100 ∧
      (∀ j,j<a.indices 131150 → f.memory j=a.memory j) ∧
      (∀ i,clean i → (i<131100 ∨ 131119 < i) → f.indices i=a.indices i) ∧
      (∀ i,clean i → (i<131101 ∨ 131147 < i) → f.registers i=a.registers i) := by
  obtain ⟨t,g,ex,h,ct,row,_,fr,ix⟩:=cached_complex p D ζ start sig ticks sg a pc (fieldBits p) (penaltyHeight p:ℤ) M
    (by exact_mod_cast (field_width p).1) (field_width p).2.2 bounds c raw nom
  let s:={g with pc:=0}
  have ni (i : ℕ) (cl : clean i) : s.indices i=a.indices i:=(ix i cl).1
  have rg (i : ℕ) (cl : clean i) : s.registers i=a.registers i:=(ix i cl).2
  have low (j : ℕ) (hj : j<a.indices 131150) : s.memory j=a.memory j:=fr j (Or.inl hj)
  have ul (j : Fin p.n) : atReal p.n (s.indices 130805) s j=sig.memory (nominalSignBase false p.n start+j.val):=by
    change s.memory (s.indices 130805+j.val)=_;rw [ni 130805 (by decide),low _ (by have:=j.isLt;omega)];exact u j
  have vl (j : Fin p.n) : atReal p.n (s.indices 130806) s j=sig.memory (nominalSignBase true p.n start+j.val):=by
    change s.memory (s.indices 130806+j.val)=_;rw [ni 130806 (by decide),low _ (by have:=j.isLt;omega)];exact v j
  let value:=(fun side (i : Fin p.n)=>∑ j : Fin p.n,(penaltyMesh p*(M side i.val j.val:ℝ))*sig.memory (nominalSignBase true p.n start+j.val))
  have read (side : Bool) (i : Fin p.n) : s.memory (outputPtr side a+i.val)=value side i:=by
    have e:=row side i.val i.isLt;rw [mesh,Finset.sum_range] at e;exact e
  have k:=physical_proxy p E (meshMatrix p M) s rfl ((ni _ (by decide)).trans c.dim) ((ni _ (by decide)).trans level)
    ((rg _ (by decide)).trans delta) ((rg _ (by decide)).trans radius) (value false) (value true)
    (fun i=>by simp only [value,meshMatrix,vl]) (fun i=>by simp only [value,meshMatrix,vl])
    (fun i=>by simpa [outputPtr,ni 131150 (by decide)] using read false i)
    (fun i=>by simpa [outputPtr,ni 131150 (by decide),c.dim] using read true i)
    (fun i=>by rw [ul];exact nominal_word_small p D ζ start sig ticks sg false i)
    (fun i=>by rw [vl];exact nominal_word_small p D ζ start sig ticks sg true i)
    (fun i j=>accurate false i j) (fun i j=>accurate true i j)
  obtain ⟨w,last,eg,hg,cg,mem,err,ii,rr⟩:=k
  obtain ⟨_,proxy⟩:=prior_matrices_frame (0:CMatrix p.n) E 0 0 s.memory a.memory low hist
  have nuw : nominalLeft (inputTerm p.n s)=nominalLeft (inputTerm p.n a):=by
    ext i;change (s.memory (s.indices 130805+i.val):ℂ)=(a.memory (a.indices 130805+i.val):ℂ)
    rw [ni 130805 (by decide),low _ (by have:=i.isLt;omega)]
  have nvw : nominalRight (inputTerm p.n s)=nominalRight (inputTerm p.n a):=by
    ext i;change (s.memory (s.indices 130806+i.val):ℂ)=(a.memory (a.indices 130806+i.val):ℂ)
    rw [ni 130806 (by decide),low _ (by have:=i.isLt;omega)]
  have ne : nominalDirection p.n s=nominalDirection p.n a:=by simp only [nominalDirection,nuw,nvw]
  rw [ni 130801 (by decide),ni 130802 (by decide),proxy,ne] at err
  rw [ni 130802 (by decide)] at cg
  have all:=execute_sequence twoComponents proxyCode a g last t w ex h eg
  refine ⟨_,_,all,halted_sequence _ _ _ hg,by omega,err,?_,?_,?_⟩
  · intro j hj;exact (congrFun mem j).trans (low j hj)
  · intro i cl hi;exact (ii i hi).trans (ni i cl)
  · intro i cl hi;exact (rr i hi).trans (rg i cl)

end NLARootBatch.Proxy
end
