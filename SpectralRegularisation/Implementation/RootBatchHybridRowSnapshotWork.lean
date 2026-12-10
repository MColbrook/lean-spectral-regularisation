module

public import SpectralRegularisation.Implementation.RootBatchHybridRowFrameWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

structure RowReadFrame (q s : MachineState) : Prop where
  front : s.indices 31=q.indices 31
  ix : ∀ i : ℕ, 132700 ≤ i → s.indices i=q.indices i
  scale : s.registers 132734=q.registers 132734
  oldWords : ∀ x,x<q.indices 31 → s.memory x=q.memory x

structure RawRowInputs (q : MachineState) (N T : ℝ) (z pole numerator : ℂ) (v : Fin 4→ℝ) : Prop where
  node : complexWord q.memory (q.indices 132750)=z
  poleWord : complexWord q.memory (poleRowAddr q)=pole
  nodeSpan : q.indices 132750+2≤q.indices 31
  poleSpan : poleRowAddr q+2≤q.indices 31
  productSpan : ∀ k : Fin 4,farProductAddr q k.val<q.indices 31
  matrixSpan : ∀ j<q.indices 132755,exactRowAddr q+2*j+2≤q.indices 31
  vectorSpan : ∀ j<q.indices 132755,q.indices 132756+2*(q.indices 132757*j)+2≤q.indices 31
  measured : ∀ k : Fin 4,|q.memory (farProductAddr q k.val)-v k|≤N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)
  exactDot : nearRowSum q=numerator
  splitDot : (((v 0-v 1:ℝ):ℂ)+((v 2+v 3:ℝ):ℂ)*Complex.I)=numerator

theorem row_inputs_transfer {q s : MachineState} {N T : ℝ} {z pole numerator : ℂ} {v : Fin 4→ℝ}
    (h : RowReadFrame q s) (data : RawRowInputs q N T z pole numerator v) : RawRowInputs s N T z pole numerator v := by
  have pp : poleRowAddr s=poleRowAddr q:=by simp only [poleRowAddr,h.ix 132751 (by decide),h.ix 132752 (by decide)]
  have fp (k : ℕ) : farProductAddr s k=farProductAddr q k:=by
    simp only [farProductAddr,farRowBase,h.front,h.ix 132700 (by decide),h.ix 132701 (by decide),h.ix 132752 (by decide)]
  have raw : exactRowAddr s=exactRowAddr q:=by
    simp only [exactRowAddr,h.ix 132754 (by decide),h.ix 132752 (by decide),h.ix 132755 (by decide)]
  have read (j : ℕ) (span : j+2≤q.indices 31) : complexWord s.memory j=complexWord q.memory j:=by
    apply Complex.ext
    · exact h.oldWords j (by omega)
    · exact h.oldWords (j+1) (by omega)
  have count:=h.ix 132755 (by decide)
  have vec:=h.ix 132756 (by decide)
  have stride:=h.ix 132757 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,data.splitDot⟩
  · rw [h.ix _ (by decide),read _ data.nodeSpan];exact data.node
  · rw [pp,read _ data.poleSpan];exact data.poleWord
  · rw [h.ix _ (by decide),h.front];exact data.nodeSpan
  · rw [pp,h.front];exact data.poleSpan
  · intro k;rw [fp,h.front];exact data.productSpan k
  · intro j hj;rw [raw,h.front];exact data.matrixSpan j (count ▸ hj)
  · intro j hj;rw [vec,stride,h.front];exact data.vectorSpan j (count ▸ hj)
  · intro k;rw [fp,h.oldWords _ (data.productSpan k)];exact data.measured k
  · rw [←data.exactDot];unfold nearRowSum;rw [count,raw,vec,stride]
    apply Finset.sum_congr rfl
    intro j hj
    rw [NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.oldWords (data.matrixSpan j (Finset.mem_range.mp hj)),
      NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.oldWords (data.vectorSpan j (Finset.mem_range.mp hj))]

theorem hybrid_from_snapshot {q s : MachineState} {N T : ℝ} {z pole numerator : ℂ} {v : Fin 4→ℝ}
    (pc : s.pc=0) (frame : RowReadFrame q s) (facts : RawRowInputs q N T z pole numerator v)
    (tp : 0<T) (scale : q.registers 132734=T) (n2 : 2≤N) (budget : (2*N)^4≤T) (nz : z≠pole) :
    ∃ t f,execute hybridRow t s=some f ∧ Halted hybridRow f ∧
      t≤82+(if ‖z-pole‖<1/(4*T) then 18*q.indices 132755 else 0) ∧
      ‖complexWord f.memory (farOutputAddr q)-numerator/(z-pole)‖≤1/(1000000*N^12) ∧
      (∀ x,x≠q.indices 31 → x≠q.indices 31+1 → x≠farOutputAddr q → x≠farOutputAddr q+1 → f.memory x=s.memory x) := by
  have inf:=row_inputs_transfer frame facts
  have vv (k : Fin 4) : (![v 0,v 1,v 2,v 3] : Fin 4→ℝ) k=v k:=by fin_cases k <;> rfl
  obtain ⟨t,f,ex,h,clk,near,far,mem⟩:=hybrid_row_full_frame s pc z pole T N tp (frame.scale.trans scale)
    n2 budget inf.node inf.poleWord inf.nodeSpan inf.poleSpan nz (v 0) (v 1) (v 2) (v 3)
    (fun k=>by rw [vv];exact inf.measured k)
  have out : farOutputAddr s=farOutputAddr q:=by simp only [farOutputAddr,frame.front,frame.ix 132752 (by decide)]
  rw [out] at near far mem
  rw [frame.front] at mem
  refine ⟨t,f,ex,h,?_,?_,mem⟩
  · simpa only [frame.ix 132755 (by decide)] using clk
  · by_cases tiny : ‖z-pole‖<1/(4*T)
    · rw [near tiny,inf.exactDot,sub_self,norm_zero];positivity
    · rw [←inf.splitDot];exact far (le_of_not_gt tiny)

end NLARootBatch.Packed
end
