module

public import SpectralRegularisation.Implementation.QuotientFFTScaleWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBFSShape

def blockCount (h : ℕ) : ℕ := 2^(h/2)
def blockWidth (h : ℕ) : ℕ := 2^(h/2+h%2)
def transformLength (h : ℕ) : ℕ := 2*blockCount h
def coefficientDim (h : ℕ) : ℕ := 2*blockWidth h
def nextExponent (h : ℕ) : ℕ := h/2+h%2+1
def runtimeStep (h : ℕ) : ℕ := 2*(h%2+1)

theorem quotient_remainder (h : ℕ) : h=2*(h/2)+h%2 := by omega

theorem ceil_half (h : ℕ) : (h+1)/2=h/2+h%2 := by omega

theorem nextExponent_eq (h : ℕ) : nextExponent h=(h+1)/2+1 := by
  unfold nextExponent
  omega

theorem nextExponent_lt (h : ℕ) (hh : 6 ≤ h) : nextExponent h<h := by
  rw [nextExponent_eq]
  omega

theorem shape_positive (h : ℕ) :
    0<blockCount h ∧ 0<blockWidth h ∧ 0<transformLength h ∧ 0<coefficientDim h := by
  dsimp only [transformLength,coefficientDim,blockCount,blockWidth]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem capacity_factorization (h : ℕ) : blockCount h*blockWidth h=2^h := by
  unfold blockCount blockWidth
  rw [←pow_add]
  congr 1
  omega

theorem coefficientDim_eq (h : ℕ) : coefficientDim h=2^(nextExponent h) := by
  simp only [coefficientDim,blockWidth,nextExponent,pow_succ,Nat.mul_comm]

theorem transformLength_eq (h : ℕ) : transformLength h=2^(h/2+1) := by
  simp only [transformLength,blockCount,pow_succ,Nat.mul_comm]

theorem transform_volume (h : ℕ) : transformLength h*coefficientDim h=4*2^h := by
  have hc:=capacity_factorization h
  unfold transformLength coefficientDim
  nlinarith only [hc]

theorem runtimeStep_capacity (h : ℕ) : runtimeStep h*blockCount h=coefficientDim h := by
  have hr : h%2=0 ∨ h%2=1 := by omega
  rcases hr with hr|hr <;>
    simp only [runtimeStep,coefficientDim,blockWidth,blockCount,hr,Nat.zero_add,Nat.add_zero,
      Nat.one_add,pow_succ,pow_zero,Nat.reduceAdd] <;> ring

theorem runtimeStep_eq (h : ℕ) : runtimeStep h=NLAQuotientFFTScale.rootStep h := by
  have hc : (h+1)/2-h/2=h%2 := by omega
  unfold runtimeStep NLAQuotientFFTScale.rootStep
  rw [hc]
  have hr : h%2=0 ∨ h%2=1 := by omega
  rcases hr with hr|hr <;> simp [hr]

theorem half_root (h : ℕ) :
    ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ (coefficientDim h))^(runtimeStep h))^(blockCount h)= -1 := by
  rw [←pow_mul,runtimeStep_capacity]
  exact NLAQuotientFFTPrincipalRoot.quotientRoot_pow (coefficientDim h)

theorem base_capacity (h : ℕ) (hh : h ≤ 5) : 2^h ≤ 32 := by
  exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hh

theorem nextExponent_ge_four (h : ℕ) (hh : 6 ≤ h) : 4 ≤ nextExponent h := by
  rw [nextExponent_eq]
  omega

theorem nextExponent_le_sub_two (h : ℕ) (hh : 6 ≤ h) : nextExponent h+2 ≤ h := by
  rw [nextExponent_eq]
  omega

theorem child_capacity_four_le (h : ℕ) (hh : 6 ≤ h) : 4*coefficientDim h ≤ 2^h := by
  have hp:=Nat.pow_le_pow_right (by decide : 1 ≤ 2) (nextExponent_le_sub_two h hh)
  rw [coefficientDim_eq]
  simpa only [pow_add,Nat.reducePow,Nat.mul_comm] using hp

theorem count_le_width (h : ℕ) : blockCount h ≤ blockWidth h := by
  exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)

theorem transformLength_square_le (h : ℕ) : transformLength h*transformLength h ≤ 4*2^h := by
  have hm:=Nat.mul_le_mul_left (blockCount h) (count_le_width h)
  have hc:=capacity_factorization h
  unfold transformLength
  nlinarith only [hm,hc]

theorem child_frame_space (h : ℕ) (hh : 6 ≤ h) :
    256*2^h+512*coefficientDim h ≤ 512*2^h := by
  have hc:=child_capacity_four_le h hh
  omega

def depth (h : ℕ) : ℕ :=
  if hh : h ≤ 5 then 0 else depth (nextExponent h)+1
termination_by h
decreasing_by exact nextExponent_lt h (by omega)

theorem depth_base (h : ℕ) (hh : h ≤ 5) : depth h=0 := by
  rw [depth]
  simp [hh]

theorem depth_step (h : ℕ) (hh : 6 ≤ h) : depth h=depth (nextExponent h)+1 := by
  rw [depth]
  simp [show ¬h ≤ 5 by omega]

theorem depth_le (h : ℕ) : depth h ≤ h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hh : h ≤ 5
    · rw [depth_base h hh]
      omega
    · have h6 : 6 ≤ h := by omega
      rw [depth_step h h6]
      have hn:=nextExponent_lt h h6
      have hi:=ih (nextExponent h) hn
      omega

theorem depth_power_sharp (h : ℕ) (hh : 4 ≤ h) : 2^(depth h) ≤ h-3 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hb : h ≤ 5
    · rw [depth_base h hb]
      norm_num
      omega
    · have h6 : 6 ≤ h := by omega
      have hn:=nextExponent_lt h h6
      have hi:=ih (nextExponent h) hn (nextExponent_ge_four h h6)
      rw [depth_step h h6,pow_succ]
      calc
        2^(depth (nextExponent h))*2=2*2^(depth (nextExponent h)) := Nat.mul_comm _ _
        _ ≤ 2*(nextExponent h-3) := Nat.mul_le_mul_left 2 hi
        _ ≤ h-3 := by rw [nextExponent_eq];omega

theorem depth_power_le (h : ℕ) : 2^(depth h) ≤ h+1 := by
  by_cases hh : 4 ≤ h
  · exact (depth_power_sharp h hh).trans (by omega)
  · rw [depth_base h (by omega)]
    simp

def levelExponent : ℕ→ℕ→ℕ
  | h,0 => h
  | h,d+1 => levelExponent (nextExponent h) d

def levelNodes : ℕ→ℕ→ℕ
  | _,0 => 1
  | h,d+1 => transformLength h*levelNodes (nextExponent h) d

theorem levelExponent_active (h d : ℕ) (hd : d<depth h) : 6 ≤ levelExponent h d := by
  induction d generalizing h with
  | zero =>
    change 6 ≤ h
    by_contra hh
    have hb : h ≤ 5 := by omega
    rw [depth_base h hb] at hd
    omega
  | succ d ih =>
    have hh : 6 ≤ h := by
      by_contra hn
      rw [depth_base h (by omega)] at hd
      omega
    rw [depth_step h hh] at hd
    exact ih (nextExponent h) (by omega)

theorem levelExponent_terminal (h : ℕ) : levelExponent h (depth h) ≤ 5 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hh : h ≤ 5
    · simpa only [depth_base h hh,levelExponent] using hh
    · have h6 : 6 ≤ h := by omega
      rw [depth_step h h6]
      exact ih (nextExponent h) (nextExponent_lt h h6)

theorem level_mass (h d : ℕ) (hd : d ≤ depth h) :
    levelNodes h d*2^(levelExponent h d)=4^d*2^h := by
  induction d generalizing h with
  | zero => simp [levelNodes,levelExponent]
  | succ d ih =>
    have hh : 6 ≤ h := by
      by_contra hn
      rw [depth_base h (by omega)] at hd
      omega
    have hd' : d ≤ depth (nextExponent h) := by rw [depth_step h hh] at hd;omega
    have hi:=ih (nextExponent h) hd'
    change (transformLength h*levelNodes (nextExponent h) d)*2^(levelExponent (nextExponent h) d)=_
    rw [Nat.mul_assoc,hi,←coefficientDim_eq,pow_succ]
    rw [show transformLength h*(4^d*coefficientDim h)=4^d*(transformLength h*coefficientDim h) by ring,
      transform_volume h]
    ring

end NLAQuotientProductBFSShape
