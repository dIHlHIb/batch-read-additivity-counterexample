import Puncture
import Simplex
import Pairs
namespace PIR

-- Page 4, in the order of triples.txt. z is the fourth column there.
def rows : List (Nat × Nat × Nat × Nat) := [
  (9, 219, 20004, 20160),
  (9, 237, 3858, 4032),
  (9, 246, 27145, 27328),
  (1, 603, 9636, 10176),
  (1, 19209, 14610, 29220),
  (3, 2349, 5714, 8000),
  (1, 12882, 4580, 9097),
  (3, 4187, 25764, 29888),
  (9, 1133, 5010, 6080),
  (9, 621, 29714, 30272),
  (9, 347, 6820, 7104),
  (9, 365, 13842, 14144),
  (9, 1115, 21284, 22336),
  (9, 630, 17453, 18020),
  (9, 1481, 12644, 13458),
  (2, 1874, 25380, 25673),
  (3, 7433, 13394, 10596),
  (1, 26697, 3684, 26130),
  (1, 17828, 10267, 28032),
  (2, 8676, 2889, 10898),
  (9, 1737, 7314, 6756),
  (9, 1764, 19986, 18633),
  (9, 1892, 11346, 11017),
  (9, 978, 18788, 19081),
  (9, 969, 5906, 5348),
  (9, 2898, 8905, 10660),
  (9, 1490, 9033, 9892),
  (9, 3300, 9609, 10578),
  (18, 222, 26976, 27009),
  (18, 349, 6048, 5826),
  (18, 335, 19680, 19856),
  (18, 95, 19746, 19778),
  (18, 1127, 22288, 21320),
  (18, 1117, 22880, 23810),
  (1, 350, 25824, 25985),
  (1, 700, 15489, 15874),
  (16, 1337, 5058, 5828),
  (18, 343, 7968, 7752),
  (18, 111, 13073, 13121),
  (18, 215, 29768, 29856),
  (1, 1134, 1008, 1953),
  (17, 2205, 29088, 30978),
  (18, 221, 22082, 22176),
  (18, 605, 30210, 29792),
  (18, 238, 7568, 7489),
  (18, 622, 25936, 26369),
  (18, 615, 30800, 31240),
  (18, 591, 21728, 22160),
  (18, 119, 17816, 17872),
  (18, 1103, 22736, 23712),
  (18, 231, 29000, 29072),
  (18, 207, 20064, 20112),
  (18, 599, 14112, 13640),
  (18, 1482, 20720, 21765),
  (18, 1876, 11048, 11331),
  (18, 2508, 9027, 10928),
  (18, 2501, 7320, 5474),
  (18, 359, 2992, 2792),
  (18, 1859, 25164, 25904),
  (18, 1748, 11402, 10849),
  (18, 366, 24816, 24993),
  (18, 3269, 9624, 10594),
  (18, 1477, 24984, 25698),
  (18, 2506, 7301, 5488),
  (18, 980, 17802, 18017),
  (18, 3402, 9456, 10629),
  (18, 1861, 19554, 19224),
  (18, 1492, 18657, 19722),
  (18, 2516, 11041, 8906),
  (18, 970, 3504, 3653),
  (18, 2883, 6796, 4592),
  (18, 3270, 6824, 5713),
  (18, 1733, 7280, 6794),
  (18, 4803, 13460, 9832),
  (18, 1478, 11361, 10648),
  (18, 972, 8487, 8916),
  (18, 1866, 22036, 20833),
  (18, 606, 3874, 3395),
  (18, 1484, 19523, 18864),
  (18, 1738, 12884, 13473),
  (18, 1111, 7472, 6488),
  (1, 11556, 7305, 12690),
  (1, 31296, 10825, 20534),
  (1, 23049, 374, 23360),
  (1, 8914, 5165, 14016),
  (1, 20352, 1307, 19108),
  (1, 5449, 3282, 6564),
  (1, 14544, 18477, 28866),
  (1, 18881, 2614, 17352)]

def turn (x j : Nat) : Nat :=
  ((List.range 15).map fun i =>
    if x.testBit i then 2^(if i < 6 then (i+j)%6 else 6+(i-6+j)%9) else 0).sum

def six (x : Nat) : Bool :=
  ((List.range 15).filter x.testBit).length == 6

def words := (List.range 32768).filter six
def project := BitVec.ofNat 14
def small := (words.erase 63).map project

def packs : List (List Nat) :=
  let pairs := (words.filter (fun x => decide (x < x ^^^ 63) && six (x ^^^ 63))).map
    (fun x => [x, x ^^^ 63])
  let triples := rows.flatMap fun (r,x,y,z) =>
    (List.range r).map (fun j => [turn x j, turn y j, turn z j])
  [[63]] ++ pairs ++ triples

def table : List (List V) :=
  let seen := packs.flatten.foldl (fun (a : Array Bool) x => a.set! x true) (Array.replicate 32768 false)
  ((words.filter (fun x => !seen[x]!)) :: packs).map (List.map project)

-- The sole native computation is the finite 5004-column table.
theorem sixSets : small.length = 5004 ∧ Code 1929 small := by
  apply fromTable small table
  native_decide

-- Express the gap between minima without a default value for infeasibility.
theorem separation {q : Nat} (hq : 1148 ≤ q) :
    ∃ a b, Code (8192*q) a ∧ Code 1929 b ∧
      a.length + b.length = 16383*q + 5004 ∧
      ∀ c, Code (8192*q + 1929) c →
        a.length + b.length + 2 ≤ c.length ∧
        (1161 ≤ q → a.length + b.length + 15 ≤ c.length) := by
  obtain ⟨ha,la,_⟩ := simplex q (by omega)
  obtain ⟨lb,hb⟩ := sixSets
  refine ⟨layers q, small, ha, hb, by rw [la,lb], fun c h => ?_⟩
  rw [la,lb]
  exact ⟨joint hq h, fun hq' => stronger hq' h⟩

#print axioms sixSets
#print axioms separation
end PIR
