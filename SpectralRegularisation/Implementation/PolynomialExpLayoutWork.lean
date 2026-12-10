module

public import SpectralRegularisation.Implementation.PolynomialExpProgramWork
public import SpectralRegularisation.Implementation.FixedCapacityNewtonExpWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpLayout
open Polynomial NLANewtonReciprocal

def currentBase (P B : ℕ) : ℕ := B+2*P
def logBase (P B : ℕ) : ℕ := B+4*P
def productBase (P B : ℕ) : ℕ := B+6*P
def logWorkspace (k P B : ℕ) : ℕ := B+(67*k+10)*P
def workspaceEnd (k P B : ℕ) : ℕ := B+(201*k+28)*P

theorem power_capacity (d : ℕ) : NLATruncatedReciprocalMachine.workCapacity (2^d) (2^d)=2^d := by
  simp only [NLATruncatedReciprocalMachine.workCapacity,max_self,Nat.clog_pow 2 d (by decide)]

theorem product_end_eq (k P B : ℕ) :
    productBase P B+4*P+NLAToomRootExecution.scratchWords k P=logWorkspace k P B := by
  dsimp [productBase,logWorkspace,NLAToomRootExecution.scratchWords]
  ring

theorem log_end_eq (k P B : ℕ) :
    NLAPolynomialLogLayout.workspaceEnd k P (logWorkspace k P B)=workspaceEnd k P B := by
  rw [NLAPolynomialLogLayout.workspaceEnd_eq]
  dsimp [logWorkspace,workspaceEnd]
  ring

theorem layout_order (k P B : ℕ) :
    B+2*P=currentBase P B ∧ currentBase P B+2*P=logBase P B ∧
    logBase P B+2*P=productBase P B ∧ productBase P B+4*P≤logWorkspace k P B := by
  dsimp [currentBase,logBase,productBase,logWorkspace]
  exact ⟨rfl,by omega,by omega,by nlinarith⟩

theorem logarithm_before_workspace (k P B : ℕ) :
    currentBase P B+2*P≤logWorkspace k P B ∧ logBase P B+2*P≤logWorkspace k P B := by
  have h := (layout_order k P B).2.2
  constructor <;> dsimp [currentBase,logBase,logWorkspace] <;> nlinarith

theorem correction_degree (P : ℕ) (hP : 0<P) (g L : ℂ[X])
    (hg : g.degree<(P:WithBot ℕ)) (hL : L.degree<(P:WithBot ℕ)) :
    (1+g-L).degree<(P:WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  have hCast : (P:WithBot ℕ)≤(i:WithBot ℕ) := by exact_mod_cast hi
  have hgZero := coeff_eq_zero_of_degree_lt (hg.trans_le hCast)
  have hLZero := coeff_eq_zero_of_degree_lt (hL.trans_le hCast)
  have hiZero : i≠0 := by omega
  simp [coeff_add,coeff_sub,coeff_one,hgZero,hLZero,hiZero]

theorem correction_identity (P : ℕ) (hP : 0<P) (g L : ℂ[X])
    (hg : g.degree<(P:WithBot ℕ)) (hL : L.degree<(P:WithBot ℕ)) :
    truncate P (2-((L-g)+1))=1+g-L := by
  rw [show (2 : ℂ[X])-((L-g)+1)=1+g-L by ring]
  exact truncate_eq_self _ _ (correction_degree P hP g L hg hL)

theorem fixedStep_from_prefix (d : ℕ) (g f : ℂ[X]) (hf : f.coeff 0=1) :
    truncate (2^d) (f*(1+g-PowerSeries.trunc (2^d) (PowerSeries.logOf (f : PowerSeries ℂ))))=
      NLAFixedCapacityNewtonExp.fixedStep g f d := by
  rw [←NLAFixedCapacityNewtonExp.fixed_log_prefix f hf d]
  rfl

end NLAPolynomialExpLayout
