module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalMixedArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceDiagonalReadFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalMixedHeaderFrameWork
public import SpectralRegularisation.Implementation.RootBatchMomentMeasuredDiagonalRoomWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentGeometry
open Matrix NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def originalCompleteMomentAtlas(side:Bool):=sequenceProgram (originalTaylorAndNearAtlas side) (measuredSingletonDiagonals side)
theorem original_complete_moment_atlas {n d p floor T start r s:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (scene:@OriginalFeatureScene n d p floor T start r s side x U R a)(ctrl:ProductCacheControls n d p start a)
    (bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)(length:a.indices 187462=n-d)
    (mesh:a.registers 187464=groupMesh (momentPackingBits n p))
    (space:TicketSpatialSource x T start (a.indices 31) a)(np:1≤n)(rad:∀i,‖x i‖≤2)(unit:∀c,(∑i,Complex.normSq (U i c))≤1):
    let B:=a.indices 31
    let k:=n-d
    let q:=r*s
    let E:=B+featureSlabSize T k q
    let W:=(T+1)*k*q
    let D:=W+k+1
    let A:=pairScheduleEnd (productSlabEnd E k q (T+1)) T k
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃t f,execute (originalCompleteMomentAtlas side) t a=some f ∧ Halted (originalCompleteMomentAtlas side) f ∧
      t≤taylorSetupClock T n k r s B p+((T+1)*((T+1)*(6561*k*ticketRowRate k B q+10*k)+k*(99*Nat.clog 2 (B+1)+252)+9)+1)+extraNearPrice T k q+25*k+12 ∧
      f.indices 192100=A ∧ f.indices 192101=D ∧ f.indices 192104=W ∧ A+2*D^2≤f.indices 31 ∧ (∀z,z<B → f.memory z=a.memory z) ∧
      (∀z:ℂ,‖z‖≤2 → ∀h (i:Fin k),FirstCellRank x h i → sortedRankCell x h i∈acceptedKeys x z T h →
        ∀g,h≤g → ∀j:Fin k,FirstCellRank x g j → sortedRankCell x g j∈acceptedKeys x z T g →
        ∀u v:Fin q,‖NLAPolynomialDegree.readComplex f.memory (measuredPairAddress A D k q g j.val h i.val u.val v.val) 0
          -trueTaylorPair x U G g h j i u v‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) ∧
      (∀z:ℂ,‖z‖≤2 → ∀h (i:Fin k),FirstCellRank x h i → sortedRankCell x h i∈acceptedKeys x z T h →
        ∀j:Fin k,firstFar z (x j) T=none → ∀b:Fin q,‖NLAPolynomialDegree.readComplex f.memory (trueNearAddress A D W k q h i.val b.val j.val) 0-
          trueNearValue x U G h i j b‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) ∧
      ∀j:Fin k,‖NLAPolynomialDegree.readComplex f.memory (nearDiagonalAddress A D W j.val) 0-G j j‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  intro B k q E W D A G
  obtain ⟨t,b,run,hb,price,ba,bd,bw,low,front,old,tt,st⟩:=original_mixed_arena side x U R a pc scene ctrl space np rad unit
  obtain ⟨idx,reg⟩:=original_mixed_header_frame side run
  let c:={b with pc:=0}
  have base:c.indices 192100=A:=ba
  have stride:c.indices 192101=D:=bd
  have extra:c.indices 192104=W:=bw
  have ptr:c.indices (mantissaPort side)=a.indices (mantissaPort side):=by
    apply idx;cases side <;> decide
  have fc : a.indices 31≤c.indices 31:=low.trans (le_trans (Nat.le_add_right _ _) front)
  have bank':IntegerGramBank n d p R (c.indices (mantissaPort side)) c:=by
    rw [ptr];exact integer_bank_of_saved_prefix bank fc old
  obtain ⟨u,g,go,hg,fee,fg,ss,mem,unt,_⟩:=measured_singleton_diagonals_with_bank_room side c rfl n d p R bank'
    ((idx _ (by decide)).trans length) (reg.trans mesh) (by rw [ptr,base];exact bank.span.trans low)
  let f:=relocateState (originalTaylorAndNearAtlas side).length g
  have addr(i:ℕ):singletonDiagonalAddressFor c i=nearDiagonalAddress A D W i:=by
    simp only [singletonDiagonalAddressFor,nearDiagonalAddress,base,stride,extra]
  have keep(z:ℕ)(exclude:∀j,j<k → z≠nearDiagonalAddress A D W j ∧ z≠nearDiagonalAddress A D W j+1):g.memory z=c.memory z:=
    mem z (by simpa only [addr] using exclude)
  have small{h:ℕ}{i:Fin k}(z:ℂ)(active:sortedRankCell x h i∈acceptedKeys x z T h)(b0:Fin q):
      (h*k+i.val)*q+b0.val<W:=by
    have hT: h≤T:=(first_far_some ((accepted_key_iff x z T h (spatialPermutation x h i)).mp active)).1
    have bound:=atlas_coarse_fits (h:=h) (k:=k) (q:=q) (D:=W) (by omega : h<T+1) i.isLt (le_refl W)
    have bb:=b0.isLt;omega
  have cap:W+k≤D:=Nat.le_succ _
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ run hb go,halted_sequence _ _ _ hg,?_,
    (unt _ (by decide +kernel) (by decide)).trans base,(unt _ (by decide +kernel) (by decide)).trans stride,
    (unt _ (by decide +kernel) (by decide)).trans extra,?_,?_,?_,?_,?_⟩
  · dsimp only [k,q,B] at price fee ⊢;omega
  · change A+2*D^2≤g.indices 31
    rw [fg];exact front
  · intro z below
    apply Eq.trans (keep z ?_) (old z below)
    intro i hi;have lo:A≤nearDiagonalAddress A D W i:=Nat.le_add_right _ _
    have ba0:B≤A:=low
    have strict:z<nearDiagonalAddress A D W i:=(below.trans_le ba0).trans_le lo
    omega
  · intro z zr h i fi active gLev hg0 j fj hit alpha beta
    have value:=tt z zr h i fi active gLev hg0 j fj hit alpha beta
    have preserved:=non_diagonal_column_preserved (row:=(gLev*k+j.val)*q+alpha.val) cap (small z active beta) keep
    change ‖NLAPolynomialDegree.readComplex g.memory _ 0-_‖≤_
    rw [show NLAPolynomialDegree.readComplex g.memory (measuredPairAddress A D k q gLev j.val h i.val alpha.val beta.val) 0=
      NLAPolynomialDegree.readComplex c.memory (measuredPairAddress A D k q gLev j.val h i.val alpha.val beta.val) 0 from preserved]
    exact value
  · intro z zr h i fi active j near beta
    have value:=st z zr h i fi active j near beta
    have preserved:=non_diagonal_column_preserved (row:=W+j.val) cap (small z active beta) keep
    change ‖NLAPolynomialDegree.readComplex g.memory _ 0-_‖≤_
    rw [show NLAPolynomialDegree.readComplex g.memory (trueNearAddress A D W k q h i.val beta.val j.val) 0=
      NLAPolynomialDegree.readComplex c.memory (trueNearAddress A D W k q h i.val beta.val j.val) 0 from preserved]
    exact value
  · intro j
    have measured:=ss j
    rw [addr] at measured
    change ‖NLAPolynomialDegree.readComplex g.memory (nearDiagonalAddress A D W j.val) 0-((tailMatrix d n R)ᴴ*tailMatrix d n R) j j‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹
    exact measured
end NLARootBatch.MomentGeometry
end
