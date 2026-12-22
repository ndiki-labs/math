module
import all TeamC28CutBand00
import all TeamC28CutBand14
import all TeamC28CutBand16
import all TeamC28CutBand18
import all TeamC28CutBand20
import all TeamC28CutBand22
import all TeamC28CutBand24
import all TeamC28CutBand26

namespace Erdos556External.TeamC28CutBandAll
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem allRows : (List.range 110).all TeamC28CutRows.row = true := by
  apply FiniteBooleanRows.of_slices (width := 4) (by decide)
  intro i below
  change i < 28 at below
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TeamC28CutBand00.at00
  · exact TeamC28CutBand00.at01
  · exact TeamC28CutBand00.at02
  · exact TeamC28CutBand00.at03
  · exact TeamC28CutBand00.at04
  · exact TeamC28CutBand00.at05
  · exact TeamC28CutBand00.at06
  · exact TeamC28CutBand00.at07
  · exact TeamC28CutBand00.at08
  · exact TeamC28CutBand00.at09
  · exact TeamC28CutBand00.at10
  · exact TeamC28CutBand00.at11
  · exact TeamC28CutBand00.at12
  · exact TeamC28CutBand00.at13
  · exact TeamC28CutBand14.at14
  · exact TeamC28CutBand14.at15
  · exact TeamC28CutBand16.at16
  · exact TeamC28CutBand16.at17
  · exact TeamC28CutBand18.at18
  · exact TeamC28CutBand18.at19
  · exact TeamC28CutBand20.at20
  · exact TeamC28CutBand20.at21
  · exact TeamC28CutBand22.at22
  · exact TeamC28CutBand22.at23
  · exact TeamC28CutBand24.at24
  · exact TeamC28CutBand24.at25
  · exact TeamC28CutBand26.at26
  · exact TeamC28CutBand26.at27

theorem rows (s : Fin 110) : TeamC28CutRows.row s.val = true :=
  List.all_eq_true.mp allRows s.val (List.mem_range.mpr s.isLt)

def profile : TeamC28Profile.Profile 14 TeamC28CutCheck.Paid :=
  TeamC28CutRows.from_rows rows (by decide +kernel)

theorem cap_eq : profile.cap = C28ProfileTables.cap := rfl
theorem degree_eq : profile.degree = C28ProfileTables.degree := rfl
theorem links_eq : profile.links = C28ProfileTables.links := rfl

#print axioms rows
#print axioms profile
end Erdos556External.TeamC28CutBandAll
