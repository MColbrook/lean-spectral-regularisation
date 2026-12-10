module

public import SpectralRegularisation.Implementation.RootGeneralOriginalCacheWork
public import SpectralRegularisation.Implementation.RootGeneralTransformInverseWork
public import SpectralRegularisation.Implementation.RootGeneralCandidatePhysicalAuxiliaryWork

@[expose] public section

/-! Starting from the stored source arrays and accurate query eigenvalues,
compute the normalized basis, cache all of its original source addresses,
and return the two-sided inverse of its auxiliary coordinate transform. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAFFTClientStoredCandidatePrefix
  NLAResolventTrueVectors NLASourceDiagonalisationAccuracy NLAAuxiliaryCauchyNodes NLAStructuredCorrection
  NLARootGeneralCandidate NLARootGeneralAuxiliaryLayout NLAFFTClientStoredCandidateMatrixPrefix

def cachedInverseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLANaturalIndexCode.program originalCacheCode) (transformInverseProgram scheme)
def sourceInverseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLARootGeneralCandidate.program scheme) (cachedInverseProgram scheme)
def sourceInverseClock (q R n r s S query B : ℕ) (g : Layout) :=
  (NLALocalIterationCandidateProgram.clock q R n r s S query B+1200*(n+1)^2+
    NLARootStoredColumnDivision.clock r n+9)+1+(13+1+transformInverseClock q R g)

theorem source_inverse {q R n r s lambda Q F S query X W B : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) (D : SourceData n r s)
    (a : MachineState) (hp : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (fine : ∀ j, ‖vectorWords n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    let z:=vectorWords n a.memory query
    ∃ (ticks u : ℕ) (c f : MachineState) (C : Choices D z),
      execute (sourceInverseProgram scheme) ticks a=some f ∧ Halted (sourceInverseProgram scheme) f ∧
      execute (NLARootGeneralCandidate.program scheme) u a=some c ∧ ScaledState C c ∧
      let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
      let G:=rawMatrix c.memory (c.indices 125022) r n
      let Y:=coordinates D.eigenvals z D.Q G
      let T:=cauchyArray (shiftedNodes 8) D.eigenvals*Y*cauchyArray z (shiftedNodes 12)
      let K:=rawMatrix f.memory g.auxiliary n n
      ticks ≤ sourceInverseClock q R n r s S query B g ∧ PackBook g f ∧
      OriginalBank n r s lambda Q F S query X W B (c.indices 91088) (c.indices 125022) f ∧
      Prefix (c.indices 31) c f ∧ Prefix B a f ∧ B ≤ g.front ∧
      (∀ i,129013 ≤ i → f.indices i=a.indices i) ∧
      Words g D.eigenvals z D.Q G f ∧ Stored D lambda Q F S X W f ∧
      rawMatrix f.memory (c.indices 91088) n n=D.X₀*Y ∧ K*T=1 ∧ T*K=1 := by
  let z:=vectorWords n a.memory query
  have coarse : ∀ j, ‖z j-D.μ j‖ ≤ D.H⁻¹^(60*n) :=
    fun j=>(fine j).trans (source_radius_100_le_60 D η hη hη1)
  obtain ⟨t,c,_,_,C,ec,hc,ct,good,mem,cache,grow,high,_⟩:=
    program_with_addresses scheme hq D a hp inputs stored live oldSimple coarse
  let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
  let G:=rawMatrix c.memory (c.indices 125022) r n
  let c0:={c with pc:=0}
  let d:=NLANaturalIndexCode.run originalCacheCode c0
  let d0:={d with pc:=0}
  have dm : d0.memory=c.memory:=NLANaturalIndexCode.run_memory originalCacheCode c0
  have cache0 : NLALocalIterationCandidateData.Cache n r s lambda Q F S query X W B c0:=
    ⟨cache.n_eq,cache.r_eq,cache.s_eq,cache.lambda_eq,cache.Q_eq,cache.F_eq,cache.S_eq,cache.z_eq,
      cache.X_eq,cache.W_eq,cache.B_eq,cache.zero_eq⟩
  have addresses:=original_cache c0 cache0
  obtain ⟨layout,lv,rwds⟩:=adoption_inputs D stored live good cache grow mem
  have ld : memoryLayout d0=g := (original_cache_layout c0).trans layout
  have rd : Raw g D.eigenvals z D.Q G d0 := by
    constructor <;> rw [dm]
    · exact rwds.lambda
    · exact rwds.query
    · exact rwds.qptr
  obtain ⟨basis,_,unit,_⟩:=physical_auxiliary good oldSimple η hη hη1 fine
  have hn : 1≤g.n := by change 1≤n;have:=D.dimension;omega
  obtain ⟨v,e,ee,he,cv,book,pm,hi,_,words,invl,invr⟩:=transform_inverse scheme hq d0 rfl ld hn lv rd
    (guards_from_accuracy D z oldSimple coarse) unit
  obtain ⟨ed,hd,_⟩:=NLANaturalIndexCode.program_correct originalCacheCode c0 rfl
  let p:=NLANaturalIndexCode.program originalCacheCode
  have de:=execute_sequence p (transformInverseProgram scheme) c0 d e 13 v ed hd ee
  have deh:=halted_sequence p (transformInverseProgram scheme) e he
  let p0:=NLARootGeneralCandidate.program scheme
  have all:=execute_sequence p0 (cachedInverseProgram scheme) a c (relocateState p.length e) t (13+1+v) ec hc de
  let f:=relocateState p0.length (relocateState p.length e)
  have memCF : Prefix (c.indices 31) c f := fun x hx=>(pm x hx).trans (congrFun dm x)
  have memAF : Prefix B a f := fun x hx=>(memCF x (hx.trans_le grow)).trans (mem x hx)
  have saved : Stored D lambda Q F S X W f :=
    ⟨(nodeVector_prefix _ _ _ _ _ memAF live.nodes).trans stored.nodes,
      (rawMatrix_prefix _ _ _ _ _ _ memAF live.q).trans stored.q,
      (rawMatrix_prefix _ _ _ _ _ _ memAF live.f).trans stored.f,
      (rawMatrix_prefix _ _ _ _ _ _ memAF live.leftFactor).trans stored.leftFactor,
      (rawMatrix_prefix _ _ _ _ _ _ memAF live.x).trans stored.x,
      (rawMatrix_prefix _ _ _ _ _ _ memAF live.w).trans stored.w⟩
  have basisSpan : c.indices 91088+2*n*n≤c.indices 31 := by simpa only [Nat.mul_assoc] using good.basis_live
  refine ⟨_,t,c,f,C,all,halted_sequence _ _ _ deh,ec,good,?_,book.transfer (fun _ _=>rfl),
    addresses.transfer hi,memCF,memAF,grow,?_,words.transfer lv (fun _ _=>rfl),saved,?_,invl,invr⟩
  · exact Nat.add_le_add (Nat.add_le_add_right ct 1) (Nat.add_le_add_left cv 14)
  · intro i hi'
    exact (hi i (by omega)).trans ((original_cache_frame c0 i (Or.inr hi')).trans (high i (by omega)))
  · exact (rawMatrix_prefix _ _ _ _ _ _ memCF basisSpan).trans
      ((NLARootInitialCandidateFrames.raw_square _ _ _).trans basis)

end NLARootGeneralGenerator
end
