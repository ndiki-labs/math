module
import all Odd33SixFanCatalogue

namespace Erdos556External.Odd33SixFanCertificate
open Odd35LowPattern Odd34FanData Odd34FanRule
set_option autoImplicit false

private def rowsFor (h n : Nat) : List (List (Edge 6)) :=
  Odd35StockSets.enumerate n (available (q:=6) h)

private def checkRow (h : Nat) (pair : Fin 3) (row : List (Edge 6)) : Bool :=
    let ends := ends (q:=6) h pair
    let opts := options ends.1 ends.2
    opts.all fun b => opts.all fun c =>
      let S : Shape 6 := ⟨h,row.toFinset,ends.1,ends.2,b,c⟩
      !decide (localBound S) || searchCached S

def slice0 (h n : Nat) (pair : Fin 3) : Bool :=
  ((rowsFor h n).take 24).all (checkRow h pair)

def slice1 (h n : Nat) (pair : Fin 3) : Bool :=
  (((rowsFor h n).drop 24).take 24).all (checkRow h pair)

def slice2 (h n : Nat) (pair : Fin 3) : Bool :=
  ((rowsFor h n).drop 48).all (checkRow h pair)

theorem joined (h n : Nat) (pair : Fin 3)
    (a : slice0 h n pair=true) (b : slice1 h n pair=true) (c : slice2 h n pair=true) :
    checked h n pair=true := by
  let rows := rowsFor h n
  let test := checkRow h pair
  change (rows.take 24).all test=true at a
  change ((rows.drop 24).take 24).all test=true at b
  change (rows.drop 48).all test=true at c
  change rows.all test=true
  have tail : (rows.drop 24).all test=true := by
    rw [← List.take_append_drop 24 (rows.drop 24),List.all_append,b,List.drop_drop,c]
    rfl
  rw [←List.take_append_drop 24 rows,List.all_append,a,tail]
  rfl

end Erdos556External.Odd33SixFanCertificate
