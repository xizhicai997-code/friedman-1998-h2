import Result
import PB00
import PB01
import PB02
import PB03
import PB04
import PB05
import PB06
import PB07
import PB08
import PB09
import PB10
import PB11
import PB12
import PB13
import PB14
import PB15
import PB16
import PB17
import PB18
import PB19
import PB20
import PB21
import PB22
import PB23
import PB24
import PB25
import PB26
import PB27
import PB28
import PB29
import PB30
import PB31
import PB32
import PB33
import PB34
import PB35
set_option autoImplicit false
namespace Friedman

theorem allBands : WidthCoverage := by
  intro lo hi hmem
  simp only [bands, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact B00.band
  · exact B01.band
  · exact B02.band
  · exact B03.band
  · exact B04.band
  · exact B05.band
  · exact B06.band
  · exact B07.band
  · exact B08.band
  · exact B09.band
  · exact B10.band
  · exact B11.band
  · exact B12.band
  · exact B13.band
  · exact B14.band
  · exact B15.band
  · exact B16.band
  · exact B17.band
  · exact B18.band
  · exact B19.band
  · exact B20.band
  · exact B21.band
  · exact B22.band
  · exact B23.band
  · exact B24.band
  · exact B25.band
  · exact B26.band
  · exact B27.band
  · exact B28.band
  · exact B29.band
  · exact B30.band
  · exact B31.band
  · exact B32.band
  · exact B33.band
  · exact B34.band
  · exact B35.band

/-- Unconditional theorem: for every integer n >= 22, an n x n square can be tiled
    by strictly smaller positive integer squares with each side length appearing at most twice. -/
theorem conjecture : Conjecture := fromWidthCoverage allBands

/-- Explicit unit-grid coverage form of the unconditional theorem. -/
theorem fullGrid (n : Nat) (hn : 22 ≤ n) :
    ∃ L, Valid n n AnySide L ∧ ∀ x y, x < n → y < n → hits L x y = 1 := by
  obtain ⟨L, v⟩ := conjecture n hn
  exact ⟨L, v, fun _ _ hx hy => v.cover hx hy⟩

#check conjecture
#print axioms conjecture
#check fullGrid
#print axioms fullGrid
end Friedman
