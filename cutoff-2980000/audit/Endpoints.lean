module
public import Solution

/- Section 6. Direct tests of the four one-point endpoints and the
two-point expression before and after the deduction in each case. -/
public section
namespace Endpoints

section
open CaseA CaseA.Model CaseA.Model.State

theorem caseA :
    one 0.223462 < 0.99600 ∧
    one ((1 - 0.038254 - 0.065044)/2) < 0.99600 ∧
    one (1 - a - 0.038836 - 0.016849) < 0.99600 ∧
    one (1 + 0.0175361) < 0.99600 ∧
    (0.00759 + second.O)/(twoD * twoE) +
      ((0.011867 + 2*g*second.Q)/twoF + second.B*(2*(0.223462-(0.078322-0.038836-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.00759 + second.O)/(twoD * twoE) +
      ((0.011867 + 2*g*second.Q)/twoF + second.B*(2*0.223462))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseA
end

section
open CaseB CaseB.Model CaseB.Model.State

theorem caseB :
    one 0.224613 < 0.99600 ∧
    one ((1 - 0.038497 - 0.064915)/2) < 0.99600 ∧
    one (1 - a - 0.038711 - 0.017628) < 0.99600 ∧
    one (1 + 0.0176141) < 0.99600 ∧
    (0.007609 + second.O)/(twoD * twoE) +
      ((0.012451 + 2*g*second.Q)/twoF + second.B*(2*(0.224613-(0.078248-0.038711-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.007609 + second.O)/(twoD * twoE) +
      ((0.012451 + 2*g*second.Q)/twoF + second.B*(2*0.224613))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseB
end

section
open CaseC CaseC.Model CaseC.Model.State

theorem caseC :
    one 0.226788 < 0.99600 ∧
    one ((1 - 0.039114 - 0.065048)/2) < 0.99600 ∧
    one (1 - a - 0.038468 - 0.019453) < 0.99600 ∧
    one (1 + 0.0178591) < 0.99600 ∧
    (0.007683 + second.O)/(twoD * twoE) +
      ((0.01376 + 2*g*second.Q)/twoF + second.B*(2*(0.226788-(0.078116-0.038468-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.007683 + second.O)/(twoD * twoE) +
      ((0.01376 + 2*g*second.Q)/twoF + second.B*(2*0.226788))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseC
end

section
open CaseD CaseD.Model CaseD.Model.State

theorem caseD :
    one 0.230961 < 0.99600 ∧
    one ((1 - 0.040113 - 0.06546)/2) < 0.99600 ∧
    one (1 - a - 0.038233 - 0.022897) < 0.99600 ∧
    one (1 + 0.0185891) < 0.99600 ∧
    (0.007991 + second.O)/(twoD * twoE) +
      ((0.016251 + 2*g*second.Q)/twoF + second.B*(2*(0.230961-(0.078203-0.038233-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.007991 + second.O)/(twoD * twoE) +
      ((0.016251 + 2*g*second.Q)/twoF + second.B*(2*0.230961))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseD
end

section
open CaseE CaseE.Model CaseE.Model.State

theorem caseE :
    one 0.236243 < 0.99600 ∧
    one ((1 - 0.040376 - 0.0653)/2) < 0.99600 ∧
    one (1 - a - 0.038128 - 0.027383) < 0.99600 ∧
    one (1 + 0.0197101) < 0.99600 ∧
    (0.008606 + second.O)/(twoD * twoE) +
      ((0.01945 + 2*g*second.Q)/twoF + second.B*(2*(0.236243-(0.078802-0.038128-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.008606 + second.O)/(twoD * twoE) +
      ((0.01945 + 2*g*second.Q)/twoF + second.B*(2*0.236243))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseE
end

section
open CaseF CaseF.Model CaseF.Model.State

theorem caseF :
    one 0.244636 < 0.99600 ∧
    one ((1 - 0.0402 - 0.061979)/2) < 0.99600 ∧
    one (1 - a - 0.037499 - 0.036784) < 0.99600 ∧
    one (1 + 0.0198811) < 0.99600 ∧
    (0.00865 + second.O)/(twoD * twoE) +
      ((0.021665 + 2*g*second.Q)/twoF + second.B*(2*(0.244636-(0.078369-0.037499-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.00865 + second.O)/(twoD * twoE) +
      ((0.021665 + 2*g*second.Q)/twoF + second.B*(2*0.244636))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseF
end

section
open CaseG CaseG.Model CaseG.Model.State

theorem caseG :
    one 0.238822 < 0.99600 ∧
    one ((1 - 0.047296 - 0.076404)/2) < 0.99600 ∧
    one (1 - a - 0.037245 - 0.05883) < 0.99600 ∧
    one (1 + 0.0244401) < 0.99600 ∧
    (0.014274 + second.O)/(twoD * twoE) +
      ((0.024131 + 2*g*second.Q)/twoF + second.B*(2*(0.238822-(0.078042-0.037245-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.014274 + second.O)/(twoD * twoE) +
      ((0.024131 + 2*g*second.Q)/twoF + second.B*(2*0.238822))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseG
end

section
open CaseH CaseH.Model CaseH.Model.State

theorem caseH :
    one 0.243393 < 0.99600 ∧
    one ((1 - 0.049495 - 0.077224)/2) < 0.99600 ∧
    one (1 - a - 0.035809 - 0.089669) < 0.99600 ∧
    one (1 + 0.0248891) < 0.99600 ∧
    (0.014914 + second.O)/(twoD * twoE) +
      ((0.025855 + 2*g*second.Q)/twoF + second.B*(2*(0.243393-(0.076186-0.035809-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.014914 + second.O)/(twoD * twoE) +
      ((0.025855 + 2*g*second.Q)/twoF + second.B*(2*0.243393))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseH
end

section
open CaseI CaseI.Model CaseI.Model.State

theorem caseI :
    one 0.238182 < 0.99600 ∧
    one ((1 - 0.054229 - 0.087497)/2) < 0.99600 ∧
    one (1 - a - 0.034053 - 0.081987) < 0.99600 ∧
    one (1 + 0.0278611) < 0.99600 ∧
    (0.018442 + second.O)/(twoD * twoE) +
      ((0.027657 + 2*g*second.Q)/twoF + second.B*(2*(0.238182-(0.073453-0.034053-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.018442 + second.O)/(twoD * twoE) +
      ((0.027657 + 2*g*second.Q)/twoF + second.B*(2*0.238182))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseI
end

section
open CaseJ CaseJ.Model CaseJ.Model.State

theorem caseJ :
    one 0.236816 < 0.99600 ∧
    one ((1 - 0.057357 - 0.092144)/2) < 0.99600 ∧
    one (1 - a - 0.032729 - 0.075101) < 0.99600 ∧
    one (1 + 0.0281701) < 0.99600 ∧
    (0.017742 + second.O)/(twoD * twoE) +
      ((0.030413 + 2*g*second.Q)/twoF + second.B*(2*(0.236816-(0.069384-0.032729-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.017742 + second.O)/(twoD * twoE) +
      ((0.030413 + 2*g*second.Q)/twoF + second.B*(2*0.236816))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseJ
end

section
open CaseK CaseK.Model CaseK.Model.State

theorem caseK :
    one 0.234911 < 0.99600 ∧
    one ((1 - 0.059804 - 0.095325)/2) < 0.99600 ∧
    one (1 - a - 0.031586 - 0.068669) < 0.99600 ∧
    one (1 + 0.0276941) < 0.99600 ∧
    (0.015421 + second.O)/(twoD * twoE) +
      ((0.033485 + 2*g*second.Q)/twoF + second.B*(2*(0.234911-(0.062827-0.031586-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.015421 + second.O)/(twoD * twoE) +
      ((0.033485 + 2*g*second.Q)/twoF + second.B*(2*0.234911))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseK
end

section
open CaseL CaseL.Model CaseL.Model.State

theorem caseL :
    one 0.234257 < 0.99600 ∧
    one ((1 - 0.061399 - 0.09676)/2) < 0.99600 ∧
    one (1 - a - 0.039725 - 0.060491) < 0.99600 ∧
    one (1 + 0.0268101) < 0.99600 ∧
    (0.013449 + second.O)/(twoD * twoE) +
      ((0.035553 + 2*g*second.Q)/twoF + second.B*(2*(0.234257-(0.054311-0.039725-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < (0.013449 + second.O)/(twoD * twoE) +
      ((0.035553 + 2*g*second.Q)/twoF + second.B*(2*0.234257))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms caseL
end

end Endpoints
