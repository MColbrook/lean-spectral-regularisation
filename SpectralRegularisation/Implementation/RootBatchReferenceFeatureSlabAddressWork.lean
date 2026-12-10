module

public import SpectralRegularisation.Implementation.RootBatchReferenceAllocateFeatureTableWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open NLANaturalIndexCode DeterministicSpectralRegularisation

def featureSlabSize (T k q:ℕ):ℕ:=2*((T+1)*k*k*q)
def featureSlabSlot (B k q h l:ℕ):ℕ:=B+2*((h*k+l)*k*q)
def reserveFeatureSlab (side:Bool):List Assignment:=[
  .literal 192304 0,.literal 192305 1,.add 192300 31 192304,
  .mul 192302 (savedLowRank side) 190379,.add 192303 190302 192305,
  .mul 192303 192303 190490,.mul 192303 192303 190490,.mul 192303 192303 192302,
  .add 31 31 192303,.add 31 31 192303,.add 192301 31 192304]
def addressFeatureSlab:List Assignment:=[
  .mul 192303 190345 190490,.add 192303 192303 190521,.mul 192303 192303 190490,
  .mul 192303 192303 192302,.add 31 192300 192303,.add 31 31 192303]
def finishFeatureSlab:List Assignment:=[.literal 192304 0,.add 31 192301 192304]

theorem reserve_feature_slab (side:Bool) (a:MachineState):
    let f:=run (reserveFeatureSlab side) a
    let q:=a.indices (savedLowRank side)*a.indices 190379
    let endp:=a.indices 31+featureSlabSize (a.indices 190302) (a.indices 190490) q
    f.indices 192300=a.indices 31 ∧ f.indices 192301=endp ∧ f.indices 192302=q ∧ f.indices 31=endp ∧
      ∀ j,j∉[31,192300,192301,192302,192303,192304,192305] → f.indices j=a.indices j:=by
  intro f q endp
  have keep(j:ℕ)(ok:j∉[31,192300,192301,192302,192303,192304,192305]):f.indices j=a.indices j:=by
    simp at ok;cases side <;> simp [f,reserveFeatureSlab,run,applyAssignment,destination,value,Function.update_apply,savedLowRank,ok]
  refine ⟨?_,?_,?_,?_,keep⟩ <;> cases side <;>
    simp [f,q,endp,featureSlabSize,reserveFeatureSlab,run,applyAssignment,destination,value,savedLowRank,two_mul,Nat.add_assoc]
theorem address_feature_slab (a:MachineState):
    let f:=run addressFeatureSlab a
    f.indices 31=featureSlabSlot (a.indices 192300) (a.indices 190490) (a.indices 192302)
      (a.indices 190345) (a.indices 190521) ∧ ∀ j,j≠31 → j≠192303 → f.indices j=a.indices j:=by
  intro f;constructor
  · simp [f,featureSlabSlot,addressFeatureSlab,run,applyAssignment,destination,value,two_mul,Nat.add_assoc]
  · intro j lo hi;simp [f,addressFeatureSlab,run,applyAssignment,destination,value,Function.update_apply,lo,hi]
theorem finish_feature_slab (a:MachineState):
    let f:=run finishFeatureSlab a
    f.indices 31=a.indices 192301 ∧ ∀ j,j≠31 → j≠192304 → f.indices j=a.indices j:=by
  intro f;constructor
  · simp [f,finishFeatureSlab,run,applyAssignment,destination,value]
  · intro j lo hi;simp [f,finishFeatureSlab,run,applyAssignment,destination,value,Function.update_apply,lo,hi]

theorem feature_slab_room {T k q h l w:ℕ} (dep:h≤T) (rank:l<k) (width:w≤k) (B:ℕ):
    featureSlabSlot B k q h l +2*(w*q)≤B+featureSlabSize T k q:=by
  have a:=Nat.mul_le_mul_right k (show h+1≤T+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at a
  have pos:h*k+l+1≤(T+1)*k:=by omega
  have ext:=Nat.mul_le_mul_right k pos;rw [Nat.add_mul,Nat.one_mul] at ext
  have row:(h*k+l)*k+w≤(T+1)*k*k:=by omega
  have last:=Nat.mul_le_mul_right q row;rw [Nat.add_mul] at last
  unfold featureSlabSlot featureSlabSize;omega

theorem feature_slab_disjoint {B k q h l h' l' w:ℕ} (order:h*k+l<h'*k+l') (fit:w≤k):
    featureSlabSlot B k q h l+2*(w*q)≤featureSlabSlot B k q h' l':=by
  have p:=Nat.mul_le_mul_right k order
  change (h*k+l+1)*k≤(h'*k+l')*k at p;rw [Nat.add_mul,Nat.one_mul] at p
  have x:(h*k+l)*k+w≤(h'*k+l')*k:=by omega
  have y:=Nat.mul_le_mul_right q x;rw [Nat.add_mul] at y
  unfold featureSlabSlot;omega
end NLARootBatch.MomentGeometry
end
