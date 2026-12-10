module

public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasRowScanWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasTicketAddressesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
structure TaylorRowLayout (N q:ℕ) where
  ptr:ℕ
  base:ℕ
  stride:ℕ
  k:ℕ
  fineLevel:ℕ
  coarseLevel:ℕ
  coarseRank:ℕ
  fine:Fin N→Fin k
  unique:Function.Injective fine
  rowFits:∀ o:Fin N,(fineLevel*k+(fine o).val)*q+q≤stride
  colFits:(coarseLevel*k+coarseRank)*q+q≤stride
  enabled:Fin N→Prop
  fee:Fin N→ℕ
  moment:Fin N→Fin q→Fin q→ℂ
  error:ℝ
def TaylorRowLayout.addr {N q:ℕ}(L:TaylorRowLayout N q)(j:Fin N)(b v:Fin q):ℕ:=
  measuredPairAddress L.base L.stride L.k q L.fineLevel (L.fine j).val L.coarseLevel L.coarseRank b.val v.val
def TaylorRowLayout.touched {N q:ℕ}(L:TaylorRowLayout N q)(j z:ℕ):Prop:=
  ∃ hj:j<N, ∃ b v:Fin q,z=L.addr ⟨j,hj⟩ b v ∨ z=L.addr ⟨j,hj⟩ b v+1
def TaylorRowLayout.hit {N q:ℕ}(L:TaylorRowLayout N q)(j:ℕ)(m:ℕ→ℝ):Prop:=
  ∀ hj:j<N,L.enabled ⟨j,hj⟩→∀ b v:Fin q,
    ‖NLAPolynomialDegree.readComplex m (L.addr ⟨j,hj⟩ b v) 0-L.moment ⟨j,hj⟩ b v‖≤L.error
def TaylorRowLayout.scene {N q:ℕ}(L:TaylorRowLayout N q):AtlasRowScene N where
  ptr:=L.ptr
  arena:=L.base+2*L.stride^2
  fee j:=if h:j<N then L.fee ⟨j,h⟩ else 0
  touched:=L.touched
  hit:=L.hit
  stable:=by
    intro j a f frame done h active b v
    have read:NLAPolynomialDegree.readComplex f (L.addr ⟨j,h⟩ b v) 0=NLAPolynomialDegree.readComplex a (L.addr ⟨j,h⟩ b v) 0:=by
      apply read_complex_words
      · exact frame _ ⟨h,b,v,Or.inl (by simp)⟩
      · exact frame _ ⟨h,b,v,Or.inr (by simp)⟩
    rw [read];exact done h active b v
  bounded:=by
    intro j h z hz
    obtain ⟨h',b,v,hw⟩:=hz
    have rc:(L.fineLevel*L.k+(L.fine ⟨j,h⟩).val)*q+b.val<L.stride:=by have:=L.rowFits ⟨j,h⟩;have:=b.isLt;omega
    have cc:(L.coarseLevel*L.k+L.coarseRank)*q+v.val<L.stride:=by have:=L.colFits;have:=v.isLt;omega
    have raw:=measured_address_in_arena (A:=L.base) rc cc
    change L.addr ⟨j,h⟩ b v+2≤L.base+2*L.stride^2 at raw
    rcases hw with e|e <;>omega
  disjoint:=by
    intro i hi j hj ne z first second
    obtain ⟨_,b,v,ib⟩:=first
    obtain ⟨_,c,w,jc⟩:=second
    have diff:(L.fine ⟨i,hi⟩).val≠(L.fine ⟨j,hj⟩).val:=fun eq=>ne (congrArg Fin.val (L.unique (Fin.ext eq)))
    have sep(u t:ℕ)(lt:u<2)(rt:t<2):L.addr ⟨i,hi⟩ b v+u≠L.addr ⟨j,hj⟩ c w+t:=by
      apply unequal_pair_word b.isLt v.isLt c.isLt w.isLt
        (by have:=L.colFits;have:=v.isLt;omega) (by have:=L.colFits;have:=w.isLt;omega)
        (Or.inl (by omega)) lt rt
    rcases ib with e|e <;>rcases jc with u|u
    · exact (sep 0 0 (by decide) (by decide)) (by omega)
    · exact (sep 0 1 (by decide) (by decide)) (by omega)
    · exact (sep 1 0 (by decide) (by decide)) (by omega)
    · exact (sep 1 1 (by decide) (by decide)) (by omega)
end NLARootBatch.MomentGeometry
end
