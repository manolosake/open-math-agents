import Std

/-!
Certificado del ejemplo de cuatro entradas y dos salidas.
Lean 4.20.0, biblioteca estándar. Ejecutar «lean BloquesCorrelacionados.lean».
Los tres cálculos finitos se comprueban en el núcleo. Los teoremas
asintóticos y de operaciones locales se demuestran en la nota.
-/
namespace BloquesCorrelacionados

def words : Nat → List (List Char)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun tail => "IXZY".toList.map (· :: tail)

def comm (e : List Char) (s : String) : Nat :=
  ((e.zip s.toList).filter (fun (a,b) => a != 'I' && b != 'I' && a != b)).length % 2

def accepted : List (List Char) :=
  (words 4).filter (fun e => comm e "XXXX" == 0 && comm e "ZZZZ" == 0)

def labels (e : List Char) : Nat × Nat :=
  (comm e "ZIZI" + 2 * comm e "XXII", comm e "ZZII" + 2 * comm e "XIXI")

/-- Coeficientes de a^j b^(4-j), en orden j=0,...,4. -/
def hist (keep : List Char → Bool) : List Nat :=
  (List.range 5).map fun j => (accepted.filter (fun e => keep e && e.count 'I' == j)).length

def marginal : List (List Nat) :=
  [[7,4,4,0,1], [6,4,6,0,0], [6,4,6,0,0], [2,12,2,0,0]]

theorem enumeracion :
    hist (fun _ => true) = [21,24,18,0,1] ∧
    hist (fun e => labels e == (0,0)) = [3,0,0,0,1] ∧
    (List.range 4).map (fun k => hist (fun e => (labels e).1 == k)) = marginal ∧
    (List.range 4).map (fun k => hist (fun e => (labels e).2 == k)) = marginal := by
  decide +kernel

/-- Masa y derivada en el umbral, ambas multiplicadas por 6^4.
La multiplicidad de una palabra es 3^j y su puntuación es 2j-4. -/
def moments (keep : List Char → Bool) : Int × Int :=
  let atoms := accepted.filter keep
  let mass := fun (e : List Char) => (3 : Int) ^ e.count 'I'
  let slope := fun (e : List Char) => (2 * (e.count 'I' : Int) - 4) * mass e
  ((atoms.map mass).sum, (atoms.map slope).sum)

theorem en_el_umbral :
    moments (fun _ => true) = (336,96) ∧
    moments (fun e => labels e == (0,0)) = (84,312) ∧
    (List.range 4).map (fun k => (moments (fun e => (labels e).1 == k)).1) =
      [136,72,72,56] ∧
    336*27 = 7*6^4 ∧ 4*84=336 ∧
    7*(312*336 - 84*96) = 6*336^2 ∧ 136*42 = 17*336 := by
  decide +kernel

/-- Coeficientes de un cuadrado (a + b*y)^2. -/
def sq (a b : Int) : List Int := [a*a, 2*a*b, b*b]
def scaledAdd (a : List Int) (v : Int) (b : List Int) : List Int :=
  List.zipWith (fun c d => c+v*d) a b

/-- Con p_I=(15+15y)/60 y p_error=(3-y)/60, los pesos de
aceptación y de la identidad lógica llevan denominador común 3600. -/
theorem recurrencia_de_dimension_cuatro :
    scaledAdd (sq 24 12) 3 (sq 12 (-4)) = [1008,288,192] ∧
    scaledAdd (sq 15 15) 3 (sq 3 (-1)) = [252,432,228] ∧
    scaledAdd ([252,432,228].map (fun q : Int => 4*q)) (-1) [1008,288,192] =
      [0,1440,720] := by
  decide +kernel

#print axioms enumeracion
#print axioms en_el_umbral
#print axioms recurrencia_de_dimension_cuatro

end BloquesCorrelacionados
