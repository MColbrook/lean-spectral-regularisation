module

public import SpectralRegularisation.Implementation.RootBatchReferenceActiveAtlasEntryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalCompleteMomentAtlasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentGeometry
open Matrix NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
theorem original_active_moment_atlas {n d p floor τ start r s:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (scene:@OriginalFeatureScene n d p floor (τ+14) start r s side x U R a)(ctrl:ProductCacheControls n d p start a)
    (bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)(length:a.indices 187462=n-d)
    (mesh:a.registers 187464=groupMesh (momentPackingBits n p))
    (space:TicketSpatialSource x (τ+14) start (a.indices 31) a)(np:1≤n)(sep:∀i j:Fin (n-d),i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)(rad:∀i,‖x i‖≤2)(unit:∀c,(∑i,Complex.normSq (U i c))≤1):
    let T:=τ+14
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
      ∀z:ℂ,‖z‖≤2 → ∀i j:ActiveAtlasTerm k r s T,i.active x z → j.active x z →
        ‖i.entry f.memory A D W j-gramVectorPair G (i.vector x U) (j.vector x U)‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  intro T B k q E W D A G
  obtain ⟨t,f,go,hf,fee,a0,d0,w0,room,old,tt,st,ss⟩:=original_complete_moment_atlas side x U R a pc scene ctrl bank length mesh space np rad unit
  refine ⟨t,f,go,hf,fee,a0,d0,w0,room,old,?_⟩
  intro z zr i j hi hj
  exact active_atlas_entry x U z G (Matrix.isHermitian_conjTranspose_mul_self _) sep f.memory A D W _ (tt z zr) (st z zr) ss i j hi hj
end NLARootBatch.MomentGeometry
end
