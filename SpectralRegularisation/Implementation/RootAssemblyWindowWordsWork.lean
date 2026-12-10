module


public import SpectralRegularisation.Implementation.RootAssemblyWindowArithmeticWork

@[expose] public section


noncomputable section
section
set_option autoImplicit false
namespace NLARootAssemblyRowCopyFrame

variable {α : Type*} [Zero α]

/-- Word-level specification of a zero-filled parent followed by an
ordinary strided copy into one square window. The same formula covers
the retained square and the embedded child square. -/
theorem window_word {n k r₀ c₀ srcStride source dest : ℕ} (width : c₀+k≤n)
    (previous result : ℕ→α)
    (cleared : ∀ i j:Fin n,∀ b,b<2 → previous (dest+2*(i.val*n+j.val)+b)=0)
    (copied : ∀ r,r<k → ∀ u,u<2*k → result (dest+2*(r₀*n+c₀)+r*(2*n)+u)=previous (source+r*(2*srcStride)+u))
    (safe : ∀ q,(∀ r,r<k → q<dest+2*(r₀*n+c₀)+r*(2*n) ∨ dest+2*(r₀*n+c₀)+r*(2*n)+2*k≤q) → result q=previous q)
    (i j:Fin n) (b:ℕ) (hb:b<2) :
    result (dest+2*(i.val*n+j.val)+b)=
      if r₀≤ i.val ∧ i.val<r₀+k ∧ c₀≤ j.val ∧ j.val<c₀+k then
        previous (source+2*((i.val-r₀)*srcStride+(j.val-c₀))+b)
      else 0 := by
  split_ifs with inside
  · let r:=i.val-r₀
    let c:=j.val-c₀
    have rr:r₀+r=i.val:=by dsimp [r];omega
    have cc:c₀+c=j.val:=by dsimp [c];omega
    have sourceWord:=copied r (by dsimp [r];omega) (2*c+b) (by dsimp [c];omega)
    have addr : dest+2*(i.val*n+j.val)+b=dest+2*(r₀*n+c₀)+r*(2*n)+(2*c+b):=by
      rw [←rr,←cc,show dest+2*((r₀+r)*n+(c₀+c))+b=dest+(2*((r₀+r)*n+(c₀+c))+b) by omega,inside_window];omega
    rw [addr,sourceWord]
    congr 1
    change source+r*(2*srcStride)+(2*c+b)=source+2*(r*srcStride+c)+b
    ring
  · apply (safe _ _).trans (cleared i j b hb)
    intro r hr
    have skipped : i.val<r₀ ∨ r₀+k≤ i.val ∨ j.val<c₀ ∨ c₀+k≤ j.val :=by omega
    have apart:=outside_window width i j b hb skipped r hr
    omega

end NLARootAssemblyRowCopyFrame
end

end
