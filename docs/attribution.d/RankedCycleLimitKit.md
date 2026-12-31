# RankedCycleLimitKit

Adapted from [RankedSampling.lean by StudyingFather](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0d948f28d083a54a0811784e24c092d2f7062737/lean/Conjectures/EdgePublic/FerroCoolingRankedLaw/RankedSampling.lean)
at commit `0d948f28d083a54a0811784e24c092d2f7062737` under Apache-2.0.
The public source entered upstream in a verification commit. It has no separate PR or file-level copyright notice.

The adaptation isolates the criterion for arbitrary sequences of permutation laws,
uses a finite image of iterates to compute orbit sizes, and adds a worked example
for the mean cycle length at a fixed rank. It depends only on Mathlib.

StudyingFather used OpenAI GPT-6 with Codex 0.180.0 to prepare the Lean proofs
and documentation. Verification is mechanical. No independent human review is claimed.

```text
Copyright (c) 2026 StudyingFather

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
```
