module

public import SpectralRegularisation.Implementation.RootBatchAllHeadReferenceAddressesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
  NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
open NLAGeneralRectangularProductWords NLARootBatch.Pairing NLAResolventVectorAccuracy NLAFFTClientResolventStoredSourceData
open scoped Matrix.Norms.L2Operator
theorem head_query_pointer_stable {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q)
    {p:Parameters} {r l j F G d X0 W0:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2)
    (D:SourceData p.n r l) (z:Fin p.n→ℂ) (values:D.eigenvals=physicalValues p.n ref)
    (W:D.W₀=physicalW p.n ref) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (rad:‖D.B‖≤3/2)
    (inj:Function.Injective z) (R:Bool→CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    OriginalHeadTables D lv R d F G a → a.indices 181210=r → a.indices 181211=l →
    Stored D (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) X0 W0 a →
    Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) (a.indices 113707) X0 W0 (a.indices 31) →
    vectorWords p.n a.memory (a.indices 113707)=z →
    ∀{t f},execute (headAndPairings sch) t a=some f → Halted (headAndPairings sch) f → f.indices 113707=a.indices 113707:=by
  intro lv orig right left stored live nodes t out trace halt
  have away:∀ i j,z i≠D.eigenvals j:=(NLARootBatch.Packed.matched_selected_node_geometry D z near rad).2
  obtain ⟨u,b,pick,go,hb,first,C,H,base,B,pair,old⟩:=pair_inputs_for_heads D z lv R a pc orig right left stored live nodes away
  obtain ⟨v0,b0,p0,eg,hh,_,_,_,_,_,_,_,stable⟩:=produce_pairings_preserving_reference D z a pc orig.dim right left stored live nodes away
  have beq:=(execute_halted_trace_unique _ _ _ _ _ _ go eg hb hh).2
  have ptr:b.indices 113707=a.indices 113707:=beq ▸ stable 113707 (by decide) (by decide)
  let c:={b with pc:=0}
  have H0:HeadMemory D z pick lv R d F G c:=H.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl)
  have C0:CallSource D z c:=C.move (fun _ _=>rfl) (Nat.le_refl _) (fun _ _=>rfl)
  obtain ⟨v,hr,hl,f,ex,hf,last,start,sep,front,words,M,mem,ix⟩:=permanent_head_pair sch hq obs flag D z pick values W near rad inj R size c rfl H0
  have full:=execute_sequence _ _ _ _ _ _ _ go hb ex
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ trace full halt (halted_sequence _ _ _ hf)).2
  rw [eq];exact (ix 113707 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ptr
end NLARootBatch.ExactHead
end
