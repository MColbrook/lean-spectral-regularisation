module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionPositiveFramesWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorRowWordsWork

@[expose] public section

/-! Actual fresh rows and old-row preservation for positive compaction.
The input row order, ordinary H (not conjugated H) and real flags are kept. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionPositiveWords
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorCompactionPositiveExecution
open NLALocalIterationLowNumeratorCompactionPositiveFrames NLALocalIterationLowNumeratorCompactionSetup
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorRowWords

theorem compact_ends (d r F : ℕ) :
    compactBasisStar d r F+2*r*d=compactCoefficients d r F ∧
    compactCoefficients d r F+2*r*r=compactNorms d r F := by
  dsimp [compactCoefficients,compactNorms]
  constructor <;> ring

theorem fresh_basis {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (hq : q < original.indices 1) :
    ∀ i : Fin (original.indices 0),readComplex final.memory
      (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)) (q*original.indices 0+i.val)=
      readComplex initial.memory (basisStar (original.indices 0) (original.indices 1) (original.indices 31))
        (j*original.indices 0+i.val) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=compactBasisStar d r F
  let C:=compactCoefficients d r F
  let N:=compactNorms d r F
  rcases h.stages with ⟨b,c,hB,hC,hM,hI,hR⟩
  have hOrder:=NLALocalIterationLowNumeratorCompactionSpans.compact_order d r F
  have hEnd : basisTarget original q+2*d <= C:=by
    have hr:=NLALocalIterationLowAdjointGeometry.row_end d r B q hq
    have he:=(compact_ends d r F).1
    dsimp [basisTarget]
    nlinarith only [hr,he]
  have hPrefix : ∀ a,a < C → final.memory a=b.memory a:=by
    intro a ha
    exact (congrFun hM a).trans ((published_memory original q c a (by change a≠N+q;omega)).trans
      (hC.memory a (Or.inl (by dsimp [coefficientTarget];change a < C+2*(q*r);omega))))
  intro i
  have hw : readComplex final.memory (basisTarget original q) i.val=readComplex b.memory (basisTarget original q) i.val:=by
    have hi:=i.isLt
    apply Complex.ext
    · exact hPrefix _ (by change basisTarget original q+2*i.val < C;nlinarith only [hEnd,hi])
    · exact hPrefix _ (by change basisTarget original q+2*i.val+1 < C;nlinarith only [hEnd,hi])
  exact (NLAGeneralRectangularProductWords.read_shift final.memory B (q*d) i.val).symm.trans
    ((hw.trans (hB.words i.val i.isLt)).trans
      (NLAGeneralRectangularProductWords.read_shift initial.memory (basisStar d r F) (j*d) i.val))

theorem fresh_coefficients {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (hj : j < original.indices 1) (hq : q < original.indices 1) :
    ∀ k : Fin (original.indices 1),readComplex final.memory
      (compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)) (q*original.indices 1+k.val)=
      readComplex initial.memory (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31))
        (j*original.indices 1+k.val) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=compactBasisStar d r F
  let C:=compactCoefficients d r F
  let N:=compactNorms d r F
  let S:=coefficientPlain d r F
  rcases h.stages with ⟨b,c,hB,hC,hM,hI,hR⟩
  have hEnd : coefficientTarget original q+2*r <= N:=by
    have hr:=NLALocalIterationLowAdjointGeometry.row_end r r C q hq
    have he:=(compact_ends d r F).2
    dsimp [coefficientTarget]
    nlinarith only [hr,he]
  have hPrefix : ∀ a,a < N → final.memory a=c.memory a:=by
    intro a ha
    exact (congrFun hM a).trans (published_memory original q c a (by change a≠N+q;omega))
  have hSourceEnd : coefficientSource original j+2*r <= B:=by
    have hr:=NLALocalIterationLowAdjointGeometry.row_end r r S j hj
    have he:=NLALocalIterationLowNumeratorCompactionSpans.coefficient_source_before_compact d r F
    dsimp [coefficientSource]
    nlinarith only [hr,he]
  intro k
  have hk:=k.isLt
  have hw : readComplex final.memory (coefficientTarget original q) k.val=readComplex c.memory (coefficientTarget original q) k.val:=by
    apply Complex.ext
    · exact hPrefix _ (by change coefficientTarget original q+2*k.val < N;nlinarith only [hEnd,hk])
    · exact hPrefix _ (by change coefficientTarget original q+2*k.val+1 < N;nlinarith only [hEnd,hk])
  have hs : readComplex b.memory (coefficientSource original j) k.val=readComplex initial.memory (coefficientSource original j) k.val:=by
    apply Complex.ext
    · exact hB.memory _ (Or.inl (by
        change coefficientSource original j+2*k.val < B+2*(q*d)
        nlinarith only [hSourceEnd,hk,Nat.zero_le (q*d)]))
    · exact hB.memory _ (Or.inl (by
        change coefficientSource original j+2*k.val+1 < B+2*(q*d)
        nlinarith only [hSourceEnd,hk,Nat.zero_le (q*d)]))
  exact (NLAGeneralRectangularProductWords.read_shift final.memory C (q*r) k.val).symm.trans
    ((hw.trans ((hC.words k.val k.isLt).trans hs)).trans
      (NLAGeneralRectangularProductWords.read_shift initial.memory S (j*r) k.val))

theorem old_basis {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (hq : q < original.indices 1) :
    ∀ t : Fin q,∀ i : Fin (original.indices 0),readComplex final.memory
      (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)) (t.val*original.indices 0+i.val)=
      readComplex initial.memory (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31))
        (t.val*original.indices 0+i.val) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=compactBasisStar d r F
  let C:=compactCoefficients d r F
  let N:=compactNorms d r F
  have hEnds:=compact_ends d r F
  intro t i
  have ht:=t.isLt
  have hi:=i.isLt
  have hEnd:=NLAGeneralRectangularProductWords.left_end B r d t.val i.val (lt_trans ht hq) hi
  have hSame (o : ℕ) (ho : o <= 1) : final.memory (B+2*(t.val*d+i.val)+o)=initial.memory (B+2*(t.val*d+i.val)+o):=by
    apply (exact_frames h).1
    · exact other_row_address B d q t.val i.val o (by omega) hi ho
    · left
      dsimp [coefficientTarget]
      change B+2*(t.val*d+i.val)+o < C+2*(q*r)
      nlinarith only [hEnd,hEnds.1,ho,Nat.zero_le (q*r)]
    · change B+2*(t.val*d+i.val)+o≠N+q
      have hOrder:=NLALocalIterationLowNumeratorCompactionSpans.compact_order d r F
      nlinarith only [hEnd,hEnds.1,ho,hOrder.2,Nat.zero_le q]
  apply Complex.ext
  · change final.memory (_+2*(_*_+_))=initial.memory (_+2*(_*_+_))
    simpa only [Nat.add_zero] using hSame 0 (by decide)
  · exact hSame 1 (by decide)

theorem old_coefficients {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (hq : q < original.indices 1) :
    ∀ t : Fin q,∀ k : Fin (original.indices 1),readComplex final.memory
      (compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)) (t.val*original.indices 1+k.val)=
      readComplex initial.memory (compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31))
        (t.val*original.indices 1+k.val) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=compactBasisStar d r F
  let C:=compactCoefficients d r F
  let N:=compactNorms d r F
  have hEnds:=compact_ends d r F
  have hBR:=NLALocalIterationLowAdjointGeometry.row_end d r B q hq
  intro t k
  have ht:=t.isLt
  have hk:=k.isLt
  have hEnd:=NLAGeneralRectangularProductWords.left_end C r r t.val k.val (lt_trans ht hq) hk
  have hSame (o : ℕ) (ho : o <= 1) : final.memory (C+2*(t.val*r+k.val)+o)=initial.memory (C+2*(t.val*r+k.val)+o):=by
    apply (exact_frames h).1
    · right
      dsimp [basisTarget]
      change B+2*(q*d)+2*d <= C+2*(t.val*r+k.val)+o
      nlinarith only [hBR,hEnds.1,Nat.zero_le (t.val*r+k.val),Nat.zero_le o]
    · exact other_row_address C r q t.val k.val o (by omega) hk ho
    · change C+2*(t.val*r+k.val)+o≠N+q
      nlinarith only [hEnd,hEnds.2,ho,Nat.zero_le q]
  apply Complex.ext
  · change final.memory (_+2*(_*_+_))=initial.memory (_+2*(_*_+_))
    simpa only [Nat.add_zero] using hSame 0 (by decide)
  · exact hSame 1 (by decide)

theorem old_flags {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (hq : q < original.indices 1) :
    ∀ t : Fin q,final.memory (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val)=
      initial.memory (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=compactBasisStar d r F
  let C:=compactCoefficients d r F
  let N:=compactNorms d r F
  have hEnds:=compact_ends d r F
  have hBR:=NLALocalIterationLowAdjointGeometry.row_end d r B q hq
  have hCR:=NLALocalIterationLowAdjointGeometry.row_end r r C q hq
  have hOrder:=NLALocalIterationLowNumeratorCompactionSpans.compact_order d r F
  intro t
  apply (exact_frames h).1
  · right
    dsimp [basisTarget]
    change B+2*(q*d)+2*d <= N+t.val
    nlinarith only [hBR,hEnds.1,hOrder.2,Nat.zero_le t.val]
  · right
    dsimp [coefficientTarget]
    change C+2*(q*r)+2*r <= N+t.val
    nlinarith only [hCR,hEnds.2,Nat.zero_le t.val]
  · have ht:=t.isLt
    change N+t.val≠N+q
    omega

end NLALocalIterationLowNumeratorCompactionPositiveWords
end
