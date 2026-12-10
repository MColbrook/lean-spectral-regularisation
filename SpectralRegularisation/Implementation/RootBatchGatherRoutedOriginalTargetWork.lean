module

public import SpectralRegularisation.Implementation.RootBatchRoutedTargetGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventVectorAlgebra NLAResolventTrueVectors NLARootGeneralCandidate
 NLABalancedRecoveryStageSequence NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
theorem gather_routed_original_target {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (near:‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (h:ℕ) (H:D.H≤(2:ℝ)^h) (side:Bool)
    (a:MachineState) (pc:a.pc=0) (dim:a.indices 177003=n) (label:a.indices 184200=i.val)
    (wr:a.indices 177016=r) (wl:a.indices 177017=s) (exp:a.indices 140=h*(8*n)+2)
    (B:ℕ) (rawR:a.indices 113711+2*(r*n)≤B) (rawL:a.indices 113712+2*(n*s)≤B) (guard:B+2*n≤a.indices (sourcePort side 177018))
    (R:∀ k:Fin r,rawMatrix a.memory (a.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i))
    (L:∀ k:Fin s,rawMatrix a.memory (a.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k):
    let w:=if side then s else r
    let dst:=panelRowAddress a side w
    let cell:=a.indices (normBasePort side)+2*i.val
    let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
    cell<dst → dst+2*w≤scaleWordAddress a side → scaleWordAddress a side<a.indices 125 → a.indices 125≤a.indices 31 →
    19*V^2/20≤a.memory cell → a.memory cell≤21*V^2/20 →
    ∃ t f P,execute (routedAndSavedTarget side) t a=some f ∧ Halted (routedAndSavedTarget side) f ∧
      t≤56*(Nat.clog 2 (h*(8*n)+8)+1)+95*w+159 ∧ f.memory (scaleWordAddress a side)=P ∧ isBinaryScale P ∧ 0<P ∧ V/P≤2 ∧ P≤4*N ∧
      (∀ k<w,NLAPolynomialDegree.readComplex f.memory dst k=orientedAdjugateWord side D (z i) (pick.rc i) (pick.lr i) k/(P:ℂ)) ∧
      (∀ x,x<a.indices 125 → (x<dst ∨ dst+2*w≤x) → x≠scaleWordAddress a side → f.memory x=a.memory x) ∧
      ∀ k,k∈targetProtectedPorts → f.indices k=a.indices k:=by
  intro w dst cell V N before row scale cap lower upper
  let c:={run (routeTargetNormArgs side) a with pc:=0}
  obtain ⟨prep,hp,_,_,_,_,_,_⟩:=target_norm_route a pc side
  obtain ⟨mem,ix⟩:=route_target_frame a pc side
  obtain ⟨cw,cpointer,cd,origin,sc⟩:=routed_target_geometry i side a pc dim label wr wl B rawR rawL guard
  have R' (k:Fin r):rawMatrix c.memory (c.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i):=by
    rw [show c.memory=a.memory from mem,show c.indices 113711=a.indices 113711 from ix _ (by decide)];exact R k
  have L' (k:Fin s):rawMatrix c.memory (c.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k:=by
    rw [show c.memory=a.memory from mem,show c.indices 113712=a.indices 113712 from ix _ (by decide)];exact L k
  have top:c.indices 125=a.indices 125:=ix _ (by decide)
  have front:c.indices 31=a.indices 31:=ix _ (by decide)
  have md:c.memory (c.indices 132699)=a.memory cell:=by rw [show c.memory=a.memory from mem,show c.indices 132699=cell from cpointer]
  have ds:cofactorGatherDest c side=dst:=cd
  have ss:scaleWordAddress c side=scaleWordAddress a side:=sc
  obtain ⟨u,b,P,go,hb,bill,realP,bin,pos,ratio,lim,words,old⟩:=genuine_normalized_cofactor D z pick i near h H side c rfl
    ((ix _ (by decide)).trans label) ((ix _ (by decide)).trans dim) R' L' cw ((ix _ (by decide)).trans exp)
    (ds.symm ▸ origin) (by rw [ds,top];omega) (by rw [top,front];exact cap)
    (by rw [show c.indices 132699=cell from cpointer,ds];exact before) (md.symm ▸ lower) (md.symm ▸ upper)
  obtain ⟨f,save,hf,published,reading,kept,_⟩:=save_computed_target_scale (a:=c) rfl go hb realP _ words (by rw [ds,ss];exact row) old
  have allRun:=execute_sequence _ _ _ _ _ _ _ prep hp save
  refine ⟨_,_,P,allRun,halted_sequence _ _ _ hf,?_,?_,bin,pos,ratio,lim,?_,?_,routed_target_port_frame allRun⟩
  · change 6+1+(u+3)≤_;omega
  · change f.memory (scaleWordAddress a side)=_;rw [←ss];exact published
  · intro k hk;change NLAPolynomialDegree.readComplex f.memory dst k=_;rw [←ds];exact reading k hk
  · intro x hx beyond ne
    exact (kept x (top.symm ▸ hx) (ds.symm ▸ beyond) (ss.symm ▸ ne)).trans (congrFun mem x)
end NLARootBatch.Packed
end
