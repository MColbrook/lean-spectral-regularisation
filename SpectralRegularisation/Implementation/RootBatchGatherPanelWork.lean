module

public import SpectralRegularisation.Implementation.RootBatchGatherStepWork
public import SpectralRegularisation.Implementation.RootBatchGatherLabelsWork

@[expose] public section

/-! A single physical selected-row write extends a contiguous panel while
keeping earlier rows indexed by the original labels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

def Panel (mem orig : ℕ→ℝ) (dst src width : ℕ) (ids : List ℕ) : Prop :=
  ∀ k,k < ids.length → ∀ d,d<width→mem (dst+width*k+d)=orig (src+width*(ids.getD k 0)+d)

theorem panel_append (orig before after : ℕ→ℝ) (dst src width j : ℕ) (ids : List ℕ)
    (prior : Panel before orig dst src width ids)
    (keep : ∀ k,k < ids.length → ∀ d,d<width→after (dst+width*k+d)=before (dst+width*k+d))
    (newRow : ∀ d,d<width→after (dst+width*ids.length+d)=orig (src+width*j+d)) :
    Panel after orig dst src width (ids++[j]) := by
  intro k hk d hd
  simp only [List.length_append,List.length_cons,List.length_nil] at hk
  by_cases small : k < ids.length
  · have eq : (ids++[j]).getD k 0=ids.getD k 0:=by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left small]
    rw [eq,keep _ small _ hd,prior _ small _ hd]
  · have eq : k=ids.length:=by omega
    subst k
    have own : (ids++[j]).getD ids.length 0=j:=by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    rw [own];apply newRow _ hd

def flagWord (a : MachineState) (j : ℕ) := decide (a.registers 114001^2<a.memory (a.indices 130854+2*j))
def chosenIds (a : MachineState) (j : ℕ) := labels (flagWord a) (a.indices 130851) j

structure Arena (a : MachineState) : Prop where
  leftBefore : a.indices 130852+a.indices 130874*a.indices 130850≤a.indices 130857
  rightBefore : a.indices 130853+a.indices 130874*a.indices 130850≤a.indices 130857
  scoresBefore : a.indices 130854+2*a.indices 130850≤a.indices 130857
  panelsDisjoint : a.indices 130857+a.indices 130874*a.indices 130851≤a.indices 130858
  one : a.indices 130862=1
  two : a.indices 130863=2

structure Progress (a : MachineState) (j : ℕ) (s : MachineState) : Prop where
  counter : s.indices 130860=(chosenIds a j).length
  metadata : ∀ i,stable i→i≠130861→s.indices i=a.indices i
  reals : s.registers 114001=a.registers 114001
  left : Panel s.memory a.memory (a.indices 130857) (a.indices 130852) (a.indices 130874) (chosenIds a j)
  right : Panel s.memory a.memory (a.indices 130858) (a.indices 130853) (a.indices 130874) (chosenIds a j)
  memory : ∀ x,Copy.outside x (a.indices 130857) (a.indices 130874*a.indices 130851)→
    Copy.outside x (a.indices 130858) (a.indices 130874*a.indices 130851)→s.memory x=a.memory x

theorem initial_progress (a : MachineState) (zero : a.indices 130860=0) : Progress a 0 a := by
  have no : chosenIds a 0=[]:=by simp [chosenIds,labels]
  refine ⟨no ▸ zero,fun _ _ _=>rfl,rfl,?_,?_,fun _ _ _=>rfl⟩
  all_goals rw [no];intro k hk;exact (Nat.not_lt_zero _ hk).elim

theorem stride_bound (w i lim d : ℕ) (hi : i<lim) (hd : d<w) : w*i+d<w*lim := by
  have h:=Nat.mul_le_mul_left w (show i+1≤lim by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

end NLARootBatch.Gather
end
