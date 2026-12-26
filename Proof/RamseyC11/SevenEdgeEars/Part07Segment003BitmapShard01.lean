module
import all RamseyC11.TriangleSevenEarLifts
import Lean
import all RamseyC11.SevenEdgeEars.Part04
import all RamseyC11.SevenEdgeEars.Part05
import all RamseyC11.SevenEdgeEars.Part06
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part07Segment002


import all RamseyC11.SevenEdgeEars.Part07Segment003Context

section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 K6EarCores SixEarExtension RamseyC11.CliqueProfiles.Ear3Length7

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

def row0 : ShortRow := ⟨35568763575, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10)]⟩
def bank0 : Array TriangleSevenLiftSeed := #[liftSeeds24[1]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked0 : row0.checked bank0 = true := by decide +kernel

def row1 : ShortRow := ⟨35568763799, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519, 534], [(128, 0), (129, 1), (130, 0), (131, 2), (132, 0), (133, 3), (134, 4), (136, 5), (140, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (160, 7), (161, 8), (162, 9), (163, 8), (164, 7), (165, 8), (166, 9)]⟩
def bank1 : Array TriangleSevenLiftSeed := #[liftSeeds6[18]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked1 : row1.checked bank1 = true := by decide +kernel

def row2 : ShortRow := ⟨35568765455, [3, 4, 5, 6, 8], false, [5287428391696, 7906710340105, 7906846736992, 5854288577282, 7908356686528, 7906720907824, 7906710340618, 8053311832836, 7906711077400, 7924462814080, 7906842559560], [519], [(12, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (80, 11), (81, 12), (82, 9), (83, 9), (84, 10), (85, 10), (86, 9), (136, 13), (140, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 6), (165, 4), (166, 5), (168, 13), (172, 13), (257, 16), (264, 17), (288, 18), (289, 4), (296, 18), (320, 19), (321, 20)]⟩
def bank2 : Array TriangleSevenLiftSeed := #[liftSeeds1[14]'(by decide), liftSeeds2[12]'(by decide), liftSeeds2[31]'(by decide), liftSeeds19[18]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[16]'(by decide), liftSeeds21[31]'(by decide), liftSeeds5[13]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[5]'(by decide), liftSeeds23[27]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[9]'(by decide), liftSeeds9[2]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[13]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked2 : row2.checked bank2 = true := by decide +kernel

def row3 : ShortRow := ⟨35568765471, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 5287428391696, 7906711077400, 7924462814080, 5854288577282, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 13), (83, 12), (84, 14), (85, 12), (86, 14), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (168, 19), (172, 19), (264, 21), (288, 22), (296, 21), (320, 23)]⟩
def bank3 : Array TriangleSevenLiftSeed := #[liftSeeds11[26]'(by decide), liftSeeds13[28]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds2[31]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[31]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked3 : row3.checked bank3 = true := by decide +kernel

def row4 : ShortRow := ⟨35568765487, [0, 3, 4, 6, 8], false, [5287428391696, 7906710340105, 7906846736992, 5854288577282, 7908356686528, 7906720907824, 7906710340618, 8053311832836, 7906711077400, 7924462814080, 7193249399553, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 4), (20, 5), (21, 5), (22, 4), (33, 6), (35, 6), (37, 6), (40, 7), (44, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (80, 11), (81, 12), (82, 9), (83, 9), (84, 10), (85, 10), (86, 9), (129, 13), (131, 13), (133, 13), (136, 14), (140, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (161, 6), (163, 6), (165, 6), (168, 14), (172, 14), (264, 16), (288, 17), (296, 17), (320, 18)]⟩
def bank4 : Array TriangleSevenLiftSeed := #[liftSeeds11[26]'(by decide), liftSeeds13[29]'(by decide), liftSeeds1[14]'(by decide), liftSeeds19[4]'(by decide), liftSeeds2[31]'(by decide), liftSeeds19[18]'(by decide), liftSeeds21[27]'(by decide), liftSeeds21[31]'(by decide), liftSeeds5[13]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[5]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[14]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked4 : row4.checked bank4 = true := by decide +kernel

def row5 : ShortRow := ⟨35568765495, [3, 4, 6, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7195463697680, 7906711077912, 7924462814592, 7193249400066, 7906842559560], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (40, 7), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (130, 15), (131, 16), (132, 17), (133, 18), (134, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (160, 22), (161, 23), (162, 24), (163, 23), (164, 22), (165, 23), (166, 24), (168, 20), (172, 20), (264, 25), (288, 26), (296, 25), (320, 27)]⟩
def bank5 : Array TriangleSevenLiftSeed := #[liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds22[0]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked5 : row5.checked bank5 = true := by decide +kernel

def row6 : ShortRow := ⟨35568765591, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7906720785448, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 6), (162, 7), (163, 6), (164, 19), (165, 6), (166, 7), (258, 20), (264, 21), (272, 22), (274, 22), (288, 23), (290, 7), (320, 24), (322, 20), (336, 22), (338, 22)]⟩
def bank6 : Array TriangleSevenLiftSeed := #[liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[18]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked6 : row6.checked bank6 = true := by decide +kernel

def row7 : ShortRow := ⟨35568765719, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8), (160, 9), (161, 10), (162, 11), (163, 10), (164, 9), (165, 10), (166, 11), (168, 7), (172, 7)]⟩
def bank7 : Array TriangleSevenLiftSeed := #[liftSeeds6[19]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked7 : row7.checked bank7 = true := by decide +kernel

def row8 : ShortRow := ⟨35568765847, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519, 534], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (160, 9), (161, 10), (162, 11), (163, 10), (164, 9), (165, 10), (166, 11)]⟩
def bank8 : Array TriangleSevenLiftSeed := #[liftSeeds6[18]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked8 : row8.checked bank8 = true := by decide +kernel

def row9 : ShortRow := ⟨35568766487, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 4996440441616, 7906711077912, 7924462814592, 7906842559048], [519, 547], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (129, 17), (131, 18), (133, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (165, 9), (168, 20), (172, 20), (258, 22), (264, 23), (288, 24), (290, 25), (296, 23), (320, 26), (322, 22)]⟩
def bank9 : Array TriangleSevenLiftSeed := #[liftSeeds11[28]'(by decide), liftSeeds13[31]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds19[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[1]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[6]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked9 : row9.checked bank9 = true := by decide +kernel

def row10 : ShortRow := ⟨35568766495, [2, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 5287428391696, 7906711077400, 7924462814080, 5854288577282, 7906842559048], [519], [(5, 0), (6, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (36, 9), (37, 10), (38, 11), (40, 12), (44, 13), (65, 14), (66, 15), (67, 14), (68, 16), (69, 14), (70, 16), (80, 17), (81, 14), (82, 15), (83, 14), (84, 16), (85, 14), (86, 16), (132, 18), (133, 19), (134, 20), (136, 21), (140, 21), (144, 22), (145, 22), (146, 22), (147, 22), (148, 22), (149, 22), (150, 22), (164, 23), (165, 10), (166, 11), (168, 21), (172, 21), (264, 24), (288, 25), (296, 24), (320, 26)]⟩
def bank10 : Array TriangleSevenLiftSeed := #[liftSeeds13[31]'(by decide), liftSeeds29[24]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds2[31]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds4[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds21[31]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[6]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked10 : row10.checked bank10 = true := by decide +kernel

def row11 : ShortRow := ⟨35568766519, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 4996440441616, 7906711077912, 7924462814592, 7193249400066, 7906842559048], [519, 547], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (129, 17), (131, 18), (133, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (165, 9), (168, 20), (172, 20), (264, 22), (288, 23), (296, 22), (320, 24)]⟩
def bank11 : Array TriangleSevenLiftSeed := #[liftSeeds28[23]'(by decide), liftSeeds13[31]'(by decide), liftSeeds31[4]'(by decide), liftSeeds2[13]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[0]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked11 : row11.checked bank11 = true := by decide +kernel

def row12 : ShortRow := ⟨35568767639, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7906720785448, 7924462814592, 7486451524872], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (145, 19), (147, 19), (149, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (258, 21), (288, 22), (290, 7), (320, 23), (322, 21)]⟩
def bank12 : Array TriangleSevenLiftSeed := #[liftSeeds11[29]'(by decide), liftSeeds14[1]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[14]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked12 : row12.checked bank12 = true := by decide +kernel

def row13 : ShortRow := ⟨35573121591, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank13 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked13 : row13.checked bank13 = true := by decide +kernel

def row14 : ShortRow := ⟨35573121815, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank14 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked14 : row14.checked bank14 = true := by decide +kernel

def row15 : ShortRow := ⟨35573121847, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank15 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked15 : row15.checked bank15 = true := by decide +kernel

def row16 : ShortRow := ⟨35573154319, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank16 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked16 : row16.checked bank16 = true := by decide +kernel

def row17 : ShortRow := ⟨35573154327, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank17 : Array TriangleSevenLiftSeed := #[liftSeeds20[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked17 : row17.checked bank17 = true := by decide +kernel

def row18 : ShortRow := ⟨35573154335, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank18 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked18 : row18.checked bank18 = true := by decide +kernel

def row19 : ShortRow := ⟨35573154351, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank19 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked19 : row19.checked bank19 = true := by decide +kernel

def row20 : ShortRow := ⟨35573154359, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank20 : Array TriangleSevenLiftSeed := #[liftSeeds20[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked20 : row20.checked bank20 = true := by decide +kernel

def row21 : ShortRow := ⟨35573154583, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank21 : Array TriangleSevenLiftSeed := #[liftSeeds20[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked21 : row21.checked bank21 = true := by decide +kernel

def row22 : ShortRow := ⟨35573154615, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank22 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked22 : row22.checked bank22 = true := by decide +kernel

def row23 : ShortRow := ⟨35573219863, [5], true, [7906643493409, 7906643493922, 7906720908336, 7906846737504, 7923318064416], [], [(32, 0), (36, 0), (40, 1), (44, 2), (160, 0), (164, 0), (168, 3), (172, 3)]⟩
def bank23 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked23 : row23.checked bank23 = true := by decide +kernel

def row24 : ShortRow := ⟨35573220119, [5], true, [7341492569376, 7906643493409, 7906643493922, 7906720908336, 7906846737504], [], [(32, 0), (36, 0), (40, 1), (44, 2), (160, 3), (164, 3), (168, 4), (172, 4)]⟩
def bank24 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[15]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked24 : row24.checked bank24 = true := by decide +kernel

def row25 : ShortRow := ⟨35573221911, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906842559560, 7922248516872], [], [(8, 0), (12, 1), (40, 2), (44, 3), (136, 4), (140, 4), (168, 4), (172, 4)]⟩
def bank25 : Array TriangleSevenLiftSeed := #[liftSeeds17[4]'(by decide), liftSeeds31[4]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked25 : row25.checked bank25 = true := by decide +kernel

def row26 : ShortRow := ⟨35573222167, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906842559560], [], [(8, 0), (12, 1), (40, 2), (44, 3), (136, 4), (140, 4), (168, 4), (172, 4)]⟩
def bank26 : Array TriangleSevenLiftSeed := #[liftSeeds17[4]'(by decide), liftSeeds31[4]'(by decide), liftSeeds5[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked26 : row26.checked bank26 = true := by decide +kernel

def row27 : ShortRow := ⟨35573285399, [5], true, [7906643493409, 7906643493922, 7906720908336, 7906846737504, 7908320928928, 7923318064416], [], [(32, 0), (36, 1), (40, 2), (44, 1)]⟩
def bank27 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide)]
theorem checked27 : row27.checked bank27 = true := by decide +kernel

def row28 : ShortRow := ⟨35573350935, [5], true, [7633042572576, 7906643493409, 7906643493922, 7906720908336, 7906846737504], [], [(32, 0), (36, 0), (40, 1), (44, 2), (160, 3), (164, 3), (168, 4), (172, 4)]⟩
def bank28 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked28 : row28.checked bank28 = true := by decide +kernel

def row29 : ShortRow := ⟨35573351191, [5], true, [7633042572576, 7906643493409, 7906643493922, 7906720908336, 7906846737504], [], [(32, 0), (36, 0), (40, 1), (44, 2), (160, 3), (164, 3), (168, 4), (172, 4)]⟩
def bank29 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked29 : row29.checked bank29 = true := by decide +kernel

def row30 : ShortRow := ⟨35573352983, [3], true, [7633038394632, 7906710340105, 7906710340618, 7906711077912, 7906842559560], [], [(8, 0), (12, 1), (40, 2), (44, 3), (136, 4), (140, 4), (168, 4), (172, 4)]⟩
def bank30 : Array TriangleSevenLiftSeed := #[liftSeeds17[4]'(by decide), liftSeeds31[4]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked30 : row30.checked bank30 = true := by decide +kernel

def row31 : ShortRow := ⟨35573353239, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906842559560], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3)]⟩
def bank31 : Array TriangleSevenLiftSeed := #[liftSeeds17[4]'(by decide), liftSeeds31[4]'(by decide), liftSeeds5[2]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked31 : row31.checked bank31 = true := by decide +kernel

def row32 : ShortRow := ⟨35573482007, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank32 : Array TriangleSevenLiftSeed := #[liftSeeds4[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked32 : row32.checked bank32 = true := by decide +kernel

def row33 : ShortRow := ⟨35573482135, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank33 : Array TriangleSevenLiftSeed := #[liftSeeds4[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked33 : row33.checked bank33 = true := by decide +kernel

def row34 : ShortRow := ⟨35573482263, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank34 : Array TriangleSevenLiftSeed := #[liftSeeds4[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[22]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked34 : row34.checked bank34 = true := by decide +kernel

def row35 : ShortRow := ⟨35573547543, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank35 : Array TriangleSevenLiftSeed := #[liftSeeds4[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked35 : row35.checked bank35 = true := by decide +kernel

def row36 : ShortRow := ⟨35573547799, [5], true, [7906679620648, 7906720908336, 7906846737504, 7908325229728, 4994226144001, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (288, 4), (290, 2)]⟩
def bank36 : Array TriangleSevenLiftSeed := #[liftSeeds4[1]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked36 : row36.checked bank36 = true := by decide +kernel

def row37 : ShortRow := ⟨35573613079, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7922248516872, 7908356687040], [], [(8, 0), (12, 1), (72, 2), (76, 3), (136, 4), (140, 4)]⟩
def bank37 : Array TriangleSevenLiftSeed := #[liftSeeds17[5]'(by decide), liftSeeds1[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked37 : row37.checked bank37 = true := by decide +kernel

def row38 : ShortRow := ⟨35573613335, [3], true, [7339850892552, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908356687040], [], [(8, 0), (12, 1), (72, 2), (76, 3), (136, 4), (140, 4)]⟩
def bank38 : Array TriangleSevenLiftSeed := #[liftSeeds17[5]'(by decide), liftSeeds1[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked38 : row38.checked bank38 = true := by decide +kernel

def row39 : ShortRow := ⟨35575054871, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 7906710340105, 8053311833348, 7922248516360], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (164, 0), (165, 1), (166, 2), (168, 4), (172, 4), (288, 5), (290, 2)]⟩
def bank39 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[29]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked39 : row39.checked bank39 = true := by decide +kernel

def row40 : ShortRow := ⟨35575054879, [5], true, [7906720907824, 7906846736992, 4994226144001, 7906710340618, 7924462814080, 7906710340105, 8053311832836, 5854288577282, 7922248516360], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (164, 4), (165, 1), (166, 2), (168, 5), (172, 5), (288, 6)]⟩
def bank40 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[29]'(by decide), liftSeeds33[15]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked40 : row40.checked bank40 = true := by decide +kernel

def row41 : ShortRow := ⟨35575054903, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 7906710340105, 8053311833348, 7193249400066, 7922248516360], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (164, 4), (165, 1), (166, 2), (168, 5), (172, 5), (288, 6)]⟩
def bank41 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[13]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked41 : row41.checked bank41 = true := by decide +kernel

def row42 : ShortRow := ⟨35575120399, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank42 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked42 : row42.checked bank42 = true := by decide +kernel

def row43 : ShortRow := ⟨35575120407, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7922248516360], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2), (288, 4), (290, 2)]⟩
def bank43 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked43 : row43.checked bank43 = true := by decide +kernel

def row44 : ShortRow := ⟨35575120415, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank44 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked44 : row44.checked bank44 = true := by decide +kernel

def row45 : ShortRow := ⟨35575120431, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank45 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked45 : row45.checked bank45 = true := by decide +kernel

def row46 : ShortRow := ⟨35575120439, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank46 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[3]'(by decide), liftSeeds8[13]'(by decide)]
theorem checked46 : row46.checked bank46 = true := by decide +kernel

def row47 : ShortRow := ⟨35575185943, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 4), (160, 5), (161, 1), (162, 2), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank47 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked47 : row47.checked bank47 = true := by decide +kernel

def row48 : ShortRow := ⟨35575185951, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 5), (160, 6), (161, 1), (162, 2), (164, 6), (165, 1), (166, 2), (168, 7), (172, 7)]⟩
def bank48 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked48 : row48.checked bank48 = true := by decide +kernel

def row49 : ShortRow := ⟨35575185975, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 5), (160, 6), (161, 1), (162, 2), (164, 6), (165, 1), (166, 2), (168, 7), (172, 7)]⟩
def bank49 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[14]'(by decide), liftSeeds5[2]'(by decide), liftSeeds31[29]'(by decide), liftSeeds8[21]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked49 : row49.checked bank49 = true := by decide +kernel

def row50 : ShortRow := ⟨35575251471, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank50 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked50 : row50.checked bank50 = true := by decide +kernel

def row51 : ShortRow := ⟨35575251479, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank51 : Array TriangleSevenLiftSeed := #[liftSeeds4[2]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked51 : row51.checked bank51 = true := by decide +kernel

def row52 : ShortRow := ⟨35575251487, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank52 : Array TriangleSevenLiftSeed := #[liftSeeds20[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked52 : row52.checked bank52 = true := by decide +kernel

def row53 : ShortRow := ⟨35575251503, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank53 : Array TriangleSevenLiftSeed := #[liftSeeds33[8]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked53 : row53.checked bank53 = true := by decide +kernel

def row54 : ShortRow := ⟨35575251511, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519, 643], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (164, 3), (165, 1), (166, 2)]⟩
def bank54 : Array TriangleSevenLiftSeed := #[liftSeeds20[13]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[2]'(by decide), liftSeeds8[21]'(by decide)]
theorem checked54 : row54.checked bank54 = true := by decide +kernel

def row55 : ShortRow := ⟨35577152031, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7924462814080, 7779507667776], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 3), (21, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (76, 10), (80, 12), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (129, 13), (131, 14), (133, 15), (136, 16), (140, 16), (145, 17), (147, 17), (149, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 18), (165, 4), (166, 5), (168, 16), (172, 16), (264, 19), (272, 20), (288, 21), (296, 19)]⟩
def bank55 : Array TriangleSevenLiftSeed := #[liftSeeds12[12]'(by decide), liftSeeds14[19]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[25]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked55 : row55.checked bank55 = true := by decide +kernel

def row56 : ShortRow := ⟨35577152055, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7924462814592, 7779507668288], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 3), (21, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (76, 10), (80, 12), (81, 8), (82, 13), (83, 8), (84, 10), (85, 8), (86, 10), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 4), (162, 5), (163, 4), (164, 19), (165, 4), (166, 5), (168, 17), (172, 17), (264, 20), (272, 21), (288, 22), (296, 20)]⟩
def bank56 : Array TriangleSevenLiftSeed := #[liftSeeds12[13]'(by decide), liftSeeds14[20]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[24]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked56 : row56.checked bank56 = true := by decide +kernel

def row57 : ShortRow := ⟨35577152151, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7906720785448], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 3), (21, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (65, 7), (66, 8), (67, 7), (68, 9), (69, 7), (70, 9), (72, 10), (76, 9), (80, 11), (81, 7), (82, 12), (83, 7), (84, 9), (85, 7), (86, 9), (129, 13), (131, 14), (133, 15), (136, 16), (140, 16), (145, 17), (147, 17), (149, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 18), (165, 4), (166, 5), (258, 19), (264, 20), (272, 21), (274, 21), (288, 22), (290, 5)]⟩
def bank57 : Array TriangleSevenLiftSeed := #[liftSeeds12[14]'(by decide), liftSeeds14[21]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds9[4]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked57 : row57.checked bank57 = true := by decide +kernel

def row58 : ShortRow := ⟨35577152183, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10)]⟩
def bank58 : Array TriangleSevenLiftSeed := #[liftSeeds24[1]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked58 : row58.checked bank58 = true := by decide +kernel

def row59 : ShortRow := ⟨35577152287, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7339850892040, 7924462814080, 7779507667776], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 3), (21, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (76, 10), (80, 12), (81, 8), (82, 9), (83, 8), (84, 10), (85, 8), (86, 10), (129, 13), (131, 14), (133, 15), (136, 16), (140, 16), (145, 17), (147, 17), (149, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 18), (165, 4), (166, 5), (168, 16), (172, 16), (272, 19), (288, 20)]⟩
def bank59 : Array TriangleSevenLiftSeed := #[liftSeeds12[12]'(by decide), liftSeeds14[19]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[25]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked59 : row59.checked bank59 = true := by decide +kernel

def row60 : ShortRow := ⟨35577152311, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7339850892552, 7924462814592, 7779507668288], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 3), (21, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (76, 10), (80, 12), (81, 8), (82, 13), (83, 8), (84, 10), (85, 8), (86, 10), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 4), (162, 5), (163, 4), (164, 19), (165, 4), (166, 5), (168, 17), (172, 17), (272, 20), (288, 21)]⟩
def bank60 : Array TriangleSevenLiftSeed := #[liftSeeds12[13]'(by decide), liftSeeds14[20]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[24]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked60 : row60.checked bank60 = true := by decide +kernel

def row61 : ShortRow := ⟨35577152407, [7], true, [7908356687040, 7924462814592, 7906710340105, 7906720908336, 7906710340618, 7906711077912, 7906720785448], [519, 534], [(128, 0), (129, 1), (130, 0), (131, 2), (132, 0), (133, 3), (134, 4), (136, 5), (140, 5), (144, 6), (145, 6), (146, 6), (147, 6), (148, 6), (149, 6), (160, 7), (161, 8), (162, 9), (163, 8), (164, 7), (165, 8), (166, 9)]⟩
def bank61 : Array TriangleSevenLiftSeed := #[liftSeeds6[18]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked61 : row61.checked bank61 = true := by decide +kernel

def row62 : ShortRow := ⟨35577154063, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559560, 7924462814080, 8053311832836], [], [(8, 0), (12, 0), (40, 1), (44, 1), (136, 2), (140, 2), (168, 2), (172, 2), (264, 3), (296, 4)]⟩
def bank62 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds21[31]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked62 : row62.checked bank62 = true := by decide +kernel

def row63 : ShortRow := ⟨35577154071, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (144, 18), (145, 18), (146, 18), (147, 18), (148, 18), (149, 18), (150, 18), (161, 7), (163, 7), (165, 7), (168, 17), (172, 17), (258, 19), (264, 20), (272, 21), (274, 21), (288, 22), (290, 23), (296, 20)]⟩
def bank63 : Array TriangleSevenLiftSeed := #[liftSeeds12[15]'(by decide), liftSeeds14[22]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[4]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked63 : row63.checked bank63 = true := by decide +kernel

def row64 : ShortRow := ⟨35577154079, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559560, 7924462814080, 8053311832836], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3), (264, 4), (296, 4)]⟩
def bank64 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked64 : row64.checked bank64 = true := by decide +kernel

def row65 : ShortRow := ⟨35577154095, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559560, 7924462814080, 8053311832836], [], [(8, 0), (12, 0), (40, 1), (44, 1), (136, 2), (140, 2), (168, 2), (172, 2), (264, 3), (296, 4)]⟩
def bank65 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds21[31]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked65 : row65.checked bank65 = true := by decide +kernel

def row66 : ShortRow := ⟨35577154103, [4], true, [7195463697680, 7906711077912, 7906720908336, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (81, 6), (82, 7), (83, 6), (84, 8), (85, 6), (86, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank66 : Array TriangleSevenLiftSeed := #[liftSeeds18[17]'(by decide), liftSeeds2[21]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked66 : row66.checked bank66 = true := by decide +kernel

def row67 : ShortRow := ⟨35577154199, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7906720785448, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (80, 11), (81, 8), (82, 12), (83, 8), (84, 10), (85, 8), (86, 10), (129, 13), (131, 14), (133, 15), (136, 16), (140, 16), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (161, 7), (163, 7), (165, 7), (258, 18), (264, 19), (272, 20), (274, 20), (288, 21), (290, 22)]⟩
def bank67 : Array TriangleSevenLiftSeed := #[liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[4]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked67 : row67.checked bank67 = true := by decide +kernel

def row68 : ShortRow := ⟨35577154327, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 7906710340105, 8053311833348, 7339850892552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2), (168, 5), (172, 5), (288, 6), (290, 2)]⟩
def bank68 : Array TriangleSevenLiftSeed := #[liftSeeds20[14]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked68 : row68.checked bank68 = true := by decide +kernel

def row69 : ShortRow := ⟨35577154455, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906720785448, 7906842559560], [], [(8, 0), (12, 1), (136, 2), (140, 2)]⟩
def bank69 : Array TriangleSevenLiftSeed := #[liftSeeds30[7]'(by decide), liftSeeds1[23]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked69 : row69.checked bank69 = true := by decide +kernel

def row70 : ShortRow := ⟨35577155095, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906842559048, 7924462814592, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3), (264, 4), (296, 4)]⟩
def bank70 : Array TriangleSevenLiftSeed := #[liftSeeds17[6]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked70 : row70.checked bank70 = true := by decide +kernel

def row71 : ShortRow := ⟨35577155103, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559048, 7924462814080, 8053311832836], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3), (264, 4), (296, 4)]⟩
def bank71 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked71 : row71.checked bank71 = true := by decide +kernel

def row72 : ShortRow := ⟨35577155127, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906842559048, 7924462814592, 8053311833348], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3), (264, 4), (296, 4)]⟩
def bank72 : Array TriangleSevenLiftSeed := #[liftSeeds17[6]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked72 : row72.checked bank72 = true := by decide +kernel

def row73 : ShortRow := ⟨35577156119, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7924462814592, 7779507668288], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (168, 18), (172, 18), (258, 20), (264, 21), (288, 22), (290, 23), (296, 21)]⟩
def bank73 : Array TriangleSevenLiftSeed := #[liftSeeds12[16]'(by decide), liftSeeds14[23]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds19[15]'(by decide), liftSeeds19[19]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked73 : row73.checked bank73 = true := by decide +kernel

def row74 : ShortRow := ⟨35577156127, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank74 : Array TriangleSevenLiftSeed := #[liftSeeds10[10]'(by decide), liftSeeds12[12]'(by decide), liftSeeds14[19]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked74 : row74.checked bank74 = true := by decide +kernel

def row75 : ShortRow := ⟨35577156151, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank75 : Array TriangleSevenLiftSeed := #[liftSeeds10[11]'(by decide), liftSeeds12[13]'(by decide), liftSeeds14[20]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked75 : row75.checked bank75 = true := by decide +kernel

def row76 : ShortRow := ⟨35577156375, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 2), (65, 3), (67, 3), (69, 3), (81, 3), (83, 3), (85, 3), (129, 4), (131, 5), (133, 6), (145, 7), (147, 7), (149, 7), (161, 2), (163, 2), (165, 2)]⟩
def bank76 : Array TriangleSevenLiftSeed := #[liftSeeds10[12]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked76 : row76.checked bank76 = true := by decide +kernel

def row77 : ShortRow := ⟨35577156383, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 2), (65, 3), (67, 3), (69, 3), (81, 3), (83, 3), (85, 3), (129, 4), (131, 5), (133, 6), (145, 7), (147, 7), (149, 7), (161, 2), (163, 2), (165, 2)]⟩
def bank77 : Array TriangleSevenLiftSeed := #[liftSeeds10[12]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked77 : row77.checked bank77 = true := by decide +kernel

def row78 : ShortRow := ⟨35577156407, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 2), (65, 3), (67, 3), (69, 3), (81, 3), (83, 3), (85, 3), (129, 4), (131, 5), (133, 6), (145, 7), (147, 7), (149, 7), (161, 2), (163, 2), (165, 2)]⟩
def bank78 : Array TriangleSevenLiftSeed := #[liftSeeds10[12]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked78 : row78.checked bank78 = true := by decide +kernel

def row79 : ShortRow := ⟨35577158159, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559560, 7924462814080, 8053311832836], [], [(8, 0), (12, 0), (40, 1), (44, 1), (136, 2), (140, 2), (168, 2), (172, 2), (264, 3), (296, 4)]⟩
def bank79 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds21[31]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked79 : row79.checked bank79 = true := by decide +kernel

def row80 : ShortRow := ⟨35577158167, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7924462814592, 7779507668288, 7906842559560], [519, 550], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 3), (21, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (40, 7), (44, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (80, 11), (81, 8), (82, 12), (83, 8), (84, 10), (85, 8), (86, 10), (129, 13), (131, 14), (133, 15), (136, 16), (140, 16), (145, 17), (147, 17), (149, 17), (160, 18), (161, 4), (162, 5), (163, 4), (164, 18), (165, 4), (168, 16), (172, 16), (258, 19), (264, 20), (288, 21), (290, 5), (296, 20)]⟩
def bank80 : Array TriangleSevenLiftSeed := #[liftSeeds12[16]'(by decide), liftSeeds14[23]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[25]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked80 : row80.checked bank80 = true := by decide +kernel

def row81 : ShortRow := ⟨35577158175, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559560, 7924462814080, 8053311832836], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3), (264, 4), (296, 4)]⟩
def bank81 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked81 : row81.checked bank81 = true := by decide +kernel

def row82 : ShortRow := ⟨35577158191, [3], true, [7906710340105, 7906710340618, 7906711077400, 7906842559560, 7924462814080, 8053311832836], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3), (264, 4), (296, 5)]⟩
def bank82 : Array TriangleSevenLiftSeed := #[liftSeeds1[8]'(by decide), liftSeeds1[14]'(by decide), liftSeeds21[31]'(by decide), liftSeeds32[17]'(by decide), liftSeeds33[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked82 : row82.checked bank82 = true := by decide +kernel

def row83 : ShortRow := ⟨35577158199, [4], true, [7486451647760, 7906711077912, 7906720908336, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (81, 6), (82, 7), (83, 6), (84, 8), (85, 6), (86, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank83 : Array TriangleSevenLiftSeed := #[liftSeeds18[17]'(by decide), liftSeeds2[21]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked83 : row83.checked bank83 = true := by decide +kernel

def row84 : ShortRow := ⟨35577160215, [0, 3, 4, 6, 8], false, [4994226144001, 7906708374546, 7906846737504, 7906710340105, 7924462814592, 7906710340618, 7906711077912, 7908356687040, 8053311833348, 7906708374033, 7906720908336, 7779507668288, 7906844771408], [519], [(3, 0), (5, 1), (12, 2), (20, 3), (33, 4), (35, 4), (37, 4), (40, 5), (44, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 8), (72, 9), (76, 8), (129, 10), (131, 11), (133, 12), (136, 13), (140, 13), (144, 14), (148, 14), (161, 4), (163, 4), (165, 4), (168, 13), (172, 13), (258, 15), (264, 16), (272, 17), (288, 18), (290, 19), (296, 16)]⟩
def bank84 : Array TriangleSevenLiftSeed := #[liftSeeds12[17]'(by decide), liftSeeds14[24]'(by decide), liftSeeds1[23]'(by decide), liftSeeds3[17]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[31]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[12]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked84 : row84.checked bank84 = true := by decide +kernel

end RamseyC11.CliqueProfiles.SevenBitmap
end
