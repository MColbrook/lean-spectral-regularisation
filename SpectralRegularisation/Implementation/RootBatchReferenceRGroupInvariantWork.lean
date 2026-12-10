module

public import SpectralRegularisation.Implementation.RootBatchRDirectoryTransportWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.GroupDriver NLARootBatch.ReferenceTransport
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

def rMutableIndices : List ℕ := [181220,183048,181221,181222,181223,181224,183010,183042,183043,183044,183045]
def RKept (k : ℕ) := 178214≤k ∧ k∉rMutableIndices

def cachedR {n : ℕ} (levels : Fin n→ℕ) (R : ℕ→ℕ→ℂ) (g : Fin (groupCount levels))
    (floor cap arena : ℕ) (mem : ℕ→ℝ) : Prop :=
  ∃ cols bias,StoredRDescriptor floor cap (arena+21*g.val) n (2^groupLevel levels g) (height levels g)
    (groupSize levels g) cols bias (fun p i j=>complexPlane p (R i (runStart levels g+j)/4)) mem

structure RGroupState {n : ℕ} (levels : Fin n→ℕ) (left : Bool) (R : ℕ→ℕ→ℂ)
    (anchor : MachineState) (j : ℕ) (s : MachineState) : Prop where
  ready : RDirectoryReady levels left R s
  growth : anchor.indices 31≤s.indices 31
  indices : ∀ k,RKept k → s.indices k=anchor.indices k
  reals : ∀ k,178207≤k → s.registers k=anchor.registers k
  frame : ∀ x,x<anchor.indices 31 →
    (x<anchor.indices (descriptorArenaPort left) ∨ anchor.indices (descriptorArenaPort left)+21*groupCount levels≤x) →
    s.memory x=anchor.memory x
  prior : ∀ k : Fin (groupCount levels),k.val<j →
    cachedR levels R k (anchor.indices 183049) (s.indices 31) (anchor.indices (descriptorArenaPort left)) s.memory

theorem RGroupState.same_data {n j : ℕ} {levels : Fin n→ℕ} {left : Bool} {R : ℕ→ℕ→ℂ} {anchor s f : MachineState}
    (h : RGroupState levels left R anchor j s) (mem : f.memory=s.memory) (regs : f.registers=s.registers)
    (ix : ∀ k,k≠181220 → k≠183048 → f.indices k=s.indices k) :
    RGroupState levels left R anchor j f := by
  have dim:=ix 133020 (by decide) (by decide)
  have cap:=ix 31 (by decide) (by decide)
  have same (x : ℕ) : f.memory x=s.memory x:=congrFun mem x
  have ports (k : ℕ) (hk : k∈[180013,183040,183041,183030,183031,183049]) : f.indices k=s.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> apply ix <;> decide
  refine ⟨h.ready.transport dim ports cap.ge (fun x _=>same x) (fun x _ _=>same x),?_,?_,?_,?_,?_⟩
  · rw [cap];exact h.growth
  · intro k hk;have outside:=hk.2
    have ne1 : k≠181220:=fun bad=>outside (bad ▸ by decide)
    have ne2 : k≠183048:=fun bad=>outside (bad ▸ by decide)
    exact (ix k ne1 ne2).trans (h.indices k hk)
  · intro k high;exact (congrFun regs k).trans (h.reals k high)
  · intro x hx outside;exact (same x).trans (h.frame x hx outside)
  · intro k small;rw [mem,cap];exact h.prior k small

end NLARootBatch.TriangularPreparation
end
