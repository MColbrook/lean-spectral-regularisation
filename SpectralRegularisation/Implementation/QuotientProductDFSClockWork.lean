module

public import SpectralRegularisation.Implementation.QuotientProductDFSRestoreWork
public import SpectralRegularisation.Implementation.QuotientProductBaseRootWork
public import SpectralRegularisation.Implementation.RootQuotientNodeRecurrenceWork

@[expose] public section

/-! The clock recurrence used by the actual DFS induction below. These
definitions and inequalities do not assert execution on their own. -/
noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSClock
open NLAQuotientProductBFSShape NLAQuotientProductDFSRestore
open NLARootQuotientTraversalCost

def localConstant : ℕ := NLAQuotientProductBaseRoot.baseConstant+20000

def workClock (h : ℕ) : ℕ :=
 if hh : h ≤ 5 then localConstant*2^h*(h+1)
 else transformLength h*workClock (nextExponent h)+localConstant*2^h*(h+1)
termination_by h
decreasing_by exact nextExponent_lt h (by omega)

def nodeBudget (H h : ℕ) : ℕ :=
 workClock h+6*(H+1)*(totalNodes h-1)

theorem workClock_base (h : ℕ) (hh : h ≤ 5) :
    workClock h=localConstant*2^h*(h+1) := by
 rw [workClock,dif_pos hh]

theorem workClock_step (h : ℕ) (hh : 6 ≤ h) :
    workClock h=transformLength h*workClock (nextExponent h)+localConstant*2^h*(h+1) := by
 rw [workClock,dif_neg (by omega : ¬h ≤ 5)]

theorem stack_scalar_bound (H h S : ℕ)
    (hs : (S+1)*2^(depth h) ≤ 2*(H+1)) : S<2*(H+1) := by
 have hp : 1 ≤ 2^(depth h):=Nat.succ_le_of_lt (pow_pos (by decide) _)
 have hm:=Nat.mul_le_mul_left (S+1) hp
 simp only [Nat.mul_one] at hm
 omega

theorem restoreClock_bound (H h S : ℕ)
    (hs : (S+1)*2^(depth h) ≤ 2*(H+1)) :
    restoreClock h S ≤ 6*(H+1)+150*(h+1) := by
 have hS:=stack_scalar_bound H h S hs
 have hh:=NLAQuotientProductShapeRoot.shapeClock_bound h
 unfold restoreClock
 omega

theorem local_tick_bound (H h S B : ℕ)
    (hs : (S+1)*2^(depth h) ≤ 2*(H+1)) :
    NLAQuotientProductShapeRoot.shapeClock h+2+6100*2^h*(h+1)+
      ((transformLength h)*(B+restoreClock h S+18*coefficientDim h+71)+16*2^h+1)+
      3000*2^h*(h+1) ≤
    (transformLength h)*B+6*(H+1)*(transformLength h)+localConstant*2^h*(h+1) := by
 have hR:=restoreClock_bound H h S hs
 have hRL:=Nat.mul_le_mul_left (transformLength h) hR
 have hD : 1 ≤ coefficientDim h := Nat.succ_le_of_lt
   (by rw [coefficientDim_eq];exact pow_pos (by decide) _)
 have hL : transformLength h ≤ 4*2^h := by
  have hh:=Nat.mul_le_mul_left (transformLength h) hD
  simpa only [Nat.mul_one,transform_volume h] using hh
 have hLH:=Nat.mul_le_mul_right (h+1) hL
 have hvol:=transform_volume h
 have hN : 1 ≤ 2^h:=Nat.succ_le_of_lt (pow_pos (by decide) h)
 have hNH:=Nat.mul_le_mul_right (h+1) hN
 simp only [Nat.one_mul] at hNH
 have hshape:=NLAQuotientProductShapeRoot.shapeClock_bound h
 unfold localConstant
 nlinarith only [hRL,hL,hLH,hvol,hNH,hshape]

theorem base_tick_bound (h : ℕ) :
    NLAQuotientProductShapeRoot.shapeClock h+2+
      (NLAQuotientProductBaseRoot.baseConstant+7)*2^h ≤
    localConstant*2^h*(h+1) := by
 have hshape:=NLAQuotientProductShapeRoot.shapeClock_bound h
 have hN : 1 ≤ 2^h:=Nat.succ_le_of_lt (pow_pos (by decide) h)
 have hNH:=Nat.mul_le_mul_right (h+1) hN
 have hmul:=Nat.mul_le_mul_left ((NLAQuotientProductBaseRoot.baseConstant+7)*2^h)
   (by omega : 1 ≤ h+1)
 simp only [Nat.one_mul,Nat.mul_one] at hNH hmul
 unfold localConstant
 nlinarith only [hshape,hNH,hmul]

theorem nodeBudget_base (H h : ℕ) (hh : h ≤ 5) :
    nodeBudget H h=workClock h := by
 simp [nodeBudget,total_nodes_base h hh]

theorem nodeBudget_step (H h : ℕ) (hh : 6 ≤ h) :
    nodeBudget H h=(transformLength h)*nodeBudget H (nextExponent h)+
      6*(H+1)*(transformLength h)+localConstant*2^h*(h+1) := by
 have hp:=total_nodes_positive (nextExponent h)
 have hsub : totalNodes (nextExponent h)-1+1=totalNodes (nextExponent h):=Nat.sub_add_cancel (by omega)
 unfold nodeBudget
 rw [workClock_step h hh,total_nodes_step_sub h hh]
 calc
  _ = transformLength h*workClock (nextExponent h)+
      6*(H+1)*(transformLength h)*(totalNodes (nextExponent h)-1+1)+
      localConstant*2^h*(h+1) := by rw [hsub];ring
  _ = _ := by ring

end NLAQuotientProductDFSClock
