module

public import SpectralRegularisation.Implementation.RootBatchRankOneProxyMismatchWork
public import SpectralRegularisation.Implementation.RootBatchPendingUpdateWork

@[expose] public section

/-! Interpretation of the actual and nominal vectors in a retained
record, with the conjugation of the stored row explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Gather

def termLeft {n : ℕ} (X : CMatrix n) (r : Term n) := realisedLeft X r.a
def termRight {n : ℕ} (W : CMatrix n) (r : Term n) := realisedRight W r.b
def nominalLeft {n : ℕ} (r : Term n) : EuclideanSpace ℂ (Fin n) := toLp 2 (fun i=>(r.u0 i:ℂ))
def nominalRight {n : ℕ} (r : Term n) : EuclideanSpace ℂ (Fin n) := toLp 2 (fun i=>(r.v0 i:ℂ))

theorem factors_decode {n : ℕ} (X W : CMatrix n) (r : Term n) :
    actual X W r=r.t • rankDirection (termLeft X r) (termRight W r) ∧
      nominal r=r.t • rankDirection (nominalLeft r) (nominalRight r) := by
  constructor
  · ext i j;simp [actual,rowOuter,rankDirection,outerProduct,termLeft,termRight,realisedLeft,realisedRight]
  · ext i j;simp [nominal,rowOuter,rankDirection,outerProduct,nominalLeft,nominalRight]

theorem accepted_record {p : Parameters} (X W : CMatrix p.n) (r : Term p.n) (point : Point p.n) (A : ℕ) (c z : ℂ)
    (scalar : r.t=(p.radius:ℂ)*z)
    (phase : PhaseChoice p point (rankDirection (termLeft X r) (termRight W r))
      (rankDirection (nominalLeft r) (nominalRight r)) A c z)
    (nearU : ‖nominalLeft r-termLeft X r‖≤signEps p.n p.L)
    (nearV : ‖nominalRight r-termRight W r‖≤signEps p.n p.L)
    (un : ‖termLeft X r‖≤1) (vn : ‖nominalRight r‖≤1/2) :
    frob (actual X W r-nominal r)≤eta p := by
  obtain ⟨ta,tn⟩:=factors_decode X W r
  rw [ta,tn,scalar]
  exact phase_mismatch p point _ _ _ _ A c z phase nearU nearV un vn

theorem append_with_proxy_budget {p : Parameters} {base k : ℕ} (B E X W : CMatrix p.n)
    (s : MachineState) (pc : s.pc=0) (dim : s.indices 130800=p.n)
    (book : s.indices 130801=base) (count : s.indices 130802=k) (away : SourcesAway p.n (recordBase p.n base k) s)
    (A : ℕ) (c z : ℂ)
    (scalar : (inputTerm p.n s).t=(p.radius:ℂ)*z)
    (phase : PhaseChoice p ⟨currentMatrix B X W base k s.memory,proxyMatrix E base k s.memory⟩
      (rankDirection (termLeft X (inputTerm p.n s)) (termRight W (inputTerm p.n s)))
      (rankDirection (nominalLeft (inputTerm p.n s)) (nominalRight (inputTerm p.n s))) A c z)
    (nearU : ‖nominalLeft (inputTerm p.n s)-termLeft X (inputTerm p.n s)‖≤signEps p.n p.L)
    (nearV : ‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤signEps p.n p.L)
    (un : ‖termLeft X (inputTerm p.n s)‖≤1) (vn : ‖nominalRight (inputTerm p.n s)‖≤1/2) :
    ∃ t f,execute appendCode t s=some f ∧ Halted appendCode f ∧ t≤36*p.n+75 ∧ f.indices 130802=k+1 ∧
      currentMatrix B X W base (k+1) f.memory=currentMatrix B X W base k s.memory+actual X W (inputTerm p.n s) ∧
      proxyMatrix E base (k+1) f.memory=proxyMatrix E base k s.memory+nominal (inputTerm p.n s) ∧
      frob ((currentMatrix B X W base (k+1) f.memory-currentMatrix B X W base k s.memory)-
        (proxyMatrix E base (k+1) f.memory-proxyMatrix E base k s.memory))≤eta p ∧
      Packet p.n (recordBase p.n base k) s f.memory := by
  obtain ⟨t,f,ex,h,ct,up,mat,proxy,packet,_⟩:=physical_update B E X W s pc dim book count away
  refine ⟨t,f,ex,h,ct,up,mat,proxy,?_,packet⟩
  rw [mat,proxy,add_sub_cancel_left,add_sub_cancel_left]
  exact accepted_record X W _ _ A c z scalar phase nearU nearV un vn

end NLARootBatch.Log
end
