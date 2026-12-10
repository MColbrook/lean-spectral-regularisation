module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPairBlockPrefixWork
public import SpectralRegularisation.Implementation.RootBatchMomentRectangularErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
open scoped BigOperators

theorem MomentBlockPrefix.gram_moments {a f:MachineState}{m q k w:ℕ}{u x:ℕ→ℕ→ℂ}
    (done:MomentBlockPrefix a m q u x q f)
    (fine:Fin m→Fin k)(coarse:Fin w→Fin k)(fi:Function.Injective fine)(ci:Function.Injective coarse)
    (U V:Fin q→Fin k→ℂ)(G:Fin k→Fin k→ℂ)(R:Fin m→Fin w→ℂ)(ε:ℝ)(pos:0≤ε)
    (hu:∀alpha i,‖U alpha i‖≤2)(hv:∀beta i,‖V beta i‖≤2)
    (uz:∀alpha i,(∀j,i≠fine j) → U alpha i=0)(vz:∀beta i,(∀j,i≠coarse j) → V beta i=0)
    (fetched:∀(alpha:Fin q)(i:Fin m),u alpha.val i.val=U alpha (fine i))
    (rect:∀i j,‖R i j-G (fine i) (coarse j)‖≤2*ε)
    (hardware:∀(beta:Fin q)(i:Fin m),‖x beta.val i.val-(∑j,R i j*V beta (coarse j))/8‖≤ε):
    ∀alpha beta:Fin q,
      ‖NLAPolynomialDegree.readComplex f.memory (momentBlockAddress a alpha.val beta.val) 0-
        (∑i,∑j,star (U alpha i)*G i j*V beta j)‖≤128*(k:ℝ)^2*ε:=by
  intro alpha beta
  rw [done.done beta.val beta.isLt alpha.val alpha.isLt]
  exact natural_rectangular_moment_error fine coarse fi ci (U alpha) (V beta) (u alpha.val) (x beta.val) G R ε pos
    (hu alpha) (hv beta) (uz alpha) (vz beta) (fetched alpha) rect (hardware beta)
end NLARootBatch.MomentConstruction
end
