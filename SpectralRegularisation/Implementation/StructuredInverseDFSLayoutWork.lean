module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildClientWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSLayout

def inputU (N w base : ℕ) : ℕ := base+2*N*N
def inputV (N w base : ℕ) : ℕ := inputU N w base+2*N*w
def inputNodes (N w base : ℕ) : ℕ := inputV N w base+2*N*w
def inputEnd (N w base : ℕ) : ℕ := inputNodes N w base+2*N
def principal (N n w base : ℕ) : ℕ := inputEnd N w base
def upper (N n w base : ℕ) : ℕ := principal N n w base+2*n*n
def lower (N n w base : ℕ) : ℕ := upper N n w base+2*n*n
def lowerRight (N n w base : ℕ) : ℕ := lower N n w base+2*n*n
def leftV (N n w base : ℕ) : ℕ := lowerRight N n w base+2*n*n
def rightV (N n w base : ℕ) : ℕ := leftV N n w base+2*n*w
def firstBase (N n w base : ℕ) : ℕ := rightV N n w base+2*n*w

def firstData (N n w base : ℕ) : NLAStructuredInverseSchurProgram.Data :=
  ⟨n,w,principal N n w base,upper N n w base,lower N n w base,lowerRight N n w base,
    inputU N w base,inputU N w base+2*n*w,leftV N n w base,rightV N n w base,
    inputNodes N w base,inputNodes N w base+2*n,firstBase N n w base⟩

def secondInverse (N n w base : ℕ) : ℕ :=
  NLAStructuredInverseSchurProgram.liveEnd (firstData N n w base)
def childBase (N n w base : ℕ) : ℕ := secondInverse N n w base+2*n*n
def nodeSpan (N n w : ℕ) : ℕ := childBase N n w 0

def afterData (N n w base : ℕ) : NLAStructuredInverseAfterChildProgram.Data :=
  NLAStructuredInverseAfterChildFirstPhase.fromFirstData (firstData N n w base)
    (secondInverse N n w base) (childBase N n w base) base

theorem childBase_formula (N n w base : ℕ) :
    childBase N n w base = base+2*N*N+4*N*w+2*N+18*n*n+12*n*w := by
  dsimp only [childBase,secondInverse,firstData,firstBase,rightV,leftV,lowerRight,lower,upper,principal,
    inputEnd,inputNodes,inputV,inputU,
    NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
    NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
    NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
    NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
    NLAStructuredInverseSchurProgram.leftFactor,NLAStructuredInverseSchurProgram.thinWords,
    NLAStructuredInverseSchurProgram.squareWords]
  ring

theorem childBase_eq_relative (N n w base : ℕ) : childBase N n w base = base+nodeSpan N n w := by
  rw [childBase_formula]
  unfold nodeSpan
  rw [childBase_formula]
  omega

theorem firstData_layout (N n w base : ℕ) (hN : N = n+n) :
    NLAStructuredInverseSchurProgram.Layout (firstData N n w base) := by
  subst N
  dsimp only [NLAStructuredInverseSchurProgram.Layout,firstData,
    NLAStructuredInverseSchurProgram.squareWords,NLAStructuredInverseSchurProgram.thinWords,
    firstBase,rightV,leftV,lowerRight,lower,upper,principal,inputEnd,inputNodes,inputV,inputU]
  repeat' apply And.intro
  all_goals nlinarith

theorem afterData_layout (N n w base : ℕ) (hN : N = n+n) :
    NLAStructuredInverseAfterChildProgram.Layout (afterData N n w base) := by
  subst N
  intro span hSpan
  simp only [afterData,NLAStructuredInverseAfterChildProgram.rawSpans,
    NLAStructuredInverseAfterChildFirstPhase.fromFirstData,List.mem_cons,List.not_mem_nil,or_false] at hSpan
  rcases hSpan with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [afterData,NLAStructuredInverseAfterChildFirstPhase.fromFirstData,
    NLAStructuredInverseAfterChildProgram.squareWords,NLAStructuredInverseAfterChildProgram.thinWords,
    childBase,secondInverse,firstData,firstBase,rightV,leftV,lowerRight,lower,upper,principal,
    inputEnd,inputNodes,inputV,inputU,
    NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
    NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
    NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
    NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
    NLAStructuredInverseSchurProgram.leftFactor,NLAStructuredInverseSchurProgram.thinWords,
    NLAStructuredInverseSchurProgram.squareWords]
  all_goals nlinarith

end NLAStructuredInverseDFSLayout
